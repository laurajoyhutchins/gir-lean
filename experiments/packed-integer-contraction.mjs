// Experimental exact signed packed contraction; not a certified GIR backend.
function packedKernel(R, a, cap, mass) {
  // Prefix coordinates 0..a-1 are exact; coordinate a is most significant.
  if (!Number.isSafeInteger(R) || R < 1 || a < 0 || cap < 0 || mass < 0n)
    throw new RangeError("invalid dimensions");
  const stride = R ** a, cells = stride * (cap + 1);
  if (!Number.isSafeInteger(cells) || cells > 2_000_000)
    throw new RangeError("experimental size guard");
  const hexWidth = Math.ceil((mass.toString(2).length + 1) / 4);
  const bits = BigInt(hexWidth * 4), half = 1n << (bits - 1n);
  const mask = (1n << (bits * BigInt(cells))) - 1n;
  const normalize = z => z & mask;
  const rank = e => {
    let k = 0, w = 1;
    for (let j = 0; j < a; j++, w *= R) {
      if (e[j] >= R) throw new RangeError("prefix overflow");
      k += e[j] * w;
    }
    return k + stride * e[a];
  };
  const encode = p => normalize(p.reduce((z, [e,c]) =>
    e[a] > cap ? z : z + (c << (bits * BigInt(rank(e)))), 0n));
  const add = (x,y) => normalize(x+y);
  const mul = (x,y) => normalize(x*y);
  const neg = x => normalize(-x);
  const owns = k => {
    for (let j = 0; j < a; j++, k = Math.floor(k/R))
      if (k % R <= cap) return false;
    return true;
  };
  // Bias every signed digit at once; the certified coefficient bound
  // prevents any borrow or carry in the biased representation.
  const offset = BigInt("0x" + ("8" + "0".repeat(hexWidth-1)).repeat(cells));
  const decode = z => {
    const hex = normalize(z+offset).toString(16).padStart(cells*hexWidth,"0");
    const out = [];
    for (let k = 0; k < cells; k++) {
      const end = hex.length-k*hexWidth;
      out.push(BigInt("0x"+hex.slice(end-hexWidth,end))-half);
    }
    return out;
  };
  // Repack in one digit pass, avoiding a growing big-integer shift/add
  // for each coefficient in the quotient reduction.
  const encodeDigits = ds => {
    if(ds.length!==cells)throw Error("wrong digit count");
    const hex=ds.map(c=>{
      const d=c+half;
      if(d<0n || d>=2n*half)throw Error("coefficient overflow");
      return d.toString(16).padStart(hexWidth,"0");
    }).reverse().join("");
    return normalize(BigInt("0x"+hex)-offset);
  };
  return {cells, bits:Number(bits), rank, encode, add, mul, neg, decode, encodeDigits, owns,
    readout:z=>decode(z).reduce((v,c,k)=>owns(k)?v+c:v,0n)};
}

function guardedKernel(a, cap, mass) {
  const R=2*cap+3, K=packedKernel(R,a,cap,mass);
  const project=e=>e.map((x,j)=>j<a?Math.min(x,cap+1):x);
  const encode=p=>K.encode(p.map(([e,c])=>[project(e),c]));
  const target=k=>{
    let out=0,w=1;
    for(let j=0;j<a;j++,w*=R,k=Math.floor(k/R))
      out+=Math.min(k%R,cap+1)*w;
    return out+k*w;
  };
  const mul=(x,y)=>{
    const raw=K.decode(K.mul(x,y)), folded=Array(K.cells).fill(0n);
    for(let k=0;k<raw.length;k++)if(raw[k]!==0n)
      folded[target(k)]+=raw[k];
    return K.encodeDigits(folded);
  };
  return {...K,encode,mul,project};
}

function runExperiment() {
  let seed=0x35c19f;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const key=e=>e.join(",");
  const mass=p=>p.reduce((s,[,c])=>s+(c<0n?-c:c),0n);
  const degree=p=>p.reduce((d,[e])=>Math.max(d,e.reduce((x,y)=>x+y,0)),0);
  const canonical=p=>{
    const m=new Map();
    for(const [e,c] of p){const k=key(e);m.set(k,(m.get(k)||0n)+c);}
    return [...m].filter(([,c])=>c!==0n).map(([k,c])=>[k.split(",").map(Number),c]);
  };
  const product=(p,q)=>canonical(p.flatMap(([e,c])=>q.map(([f,d])=>[e.map((x,j)=>x+f[j]),c*d])));
  let cases=0, coefficients=0, nonfirst=0, maxRatio=0, maxCells=0, guardCoefficients=0, maxGuardRatio=0;
  const check=(factors,width,cap)=>{
    const D=factors.reduce((z,p)=>z+degree(p),0);
    const M=factors.reduce((z,p)=>z*(mass(p)>0n?mass(p):1n),1n);
    const full=factors.reduce(product,[[Array(width).fill(0),1n]]);
    let owned=0n;
    for(let a=0;a<width;a++){
      const K=packedKernel(D+1,a,cap,M);
      const z=factors.reduce((v,p)=>K.mul(v,K.encode(p)),1n);
      const exact=Array(K.cells).fill(0n);
      let expected=0n;
      for(const [e,c] of full) {
        if(e[a]<=cap) exact[K.rank(e)]+=c;
        if(e.findIndex(x=>x<=cap)===a) expected+=c;
      }
      const got=K.decode(z);
      if(K.encodeDigits(got)!==z)throw Error("signed digit round trip");
      if(got.some((x,i)=>x!==exact[i])) throw Error("coefficient mismatch");
      const G=guardedKernel(a,cap,M);
      const gz=factors.reduce((v,p)=>G.mul(v,G.encode(p)),1n);
      const gref=Array(G.cells).fill(0n);
      for(const [e,c] of full)if(e[a]<=cap)gref[G.rank(G.project(e))]+=c;
      if(G.decode(gz).some((x,i)=>x!==gref[i]))throw Error("guarded coefficient mismatch");
      if(G.readout(gz)!==expected)throw Error("guarded ownership mismatch");
      guardCoefficients+=G.cells;
      maxGuardRatio=Math.max(maxGuardRatio,G.cells/((cap+1)*(cap+2)**a));
      const actual=K.readout(z);
      if(actual!==expected) throw Error("ownership mismatch");
      if(a>0 && expected!==0n) nonfirst++;
      owned+=actual; cases++; coefficients+=got.length;
      maxCells=Math.max(maxCells,K.cells);
      maxRatio=Math.max(maxRatio,K.cells/((cap+1)*(cap+2)**a));
    }
    if(D<=width*cap && owned!==full.reduce((s,[,c])=>s+c,0n))
      throw Error("partition mismatch");
  };
  // Cross-coordinate carry, cancellation, duplicate terms, negative leading digits.
  check([[[[2,0],-3n],[[0,1],2n]],[[[2,0],5n],[[0,0],-4n]]],2,2);
  check([[[[1,0],4n],[[1,0],-4n],[[0,0],-1n]],[[[0,1],-9n]]],2,1);
  check([[],[[[1,0],1n]]],2,1);
  for(let t=0;t<1000;t++){
    const w=2+rand(3), nf=1+rand(4), cap=rand(4);
    const factors=Array.from({length:nf},()=>Array.from({length:1+rand(5)},()=>{
      const e=Array(w).fill(0);
      for(let j=rand(4);j>0;j--)e[rand(w)]++;
      return [e,BigInt(rand(15)-7)];
    }));
    check(factors,w,cap);
  }
  return {products:1003,axisContractions:cases,coefficientsChecked:coefficients,nonfirstNonzero:nonfirst,maxCells,maxPackedToQuotientCells:maxRatio,guardCoefficients,maxGuardToQuotientCells:maxGuardRatio};
}

console.log(JSON.stringify(runExperiment(),null,2));
