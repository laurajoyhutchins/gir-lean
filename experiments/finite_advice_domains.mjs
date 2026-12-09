// Exact blockwise advice compression and binomial-only screening.
// Independent experiment; not qualified as a Lean implementation.
// Mazor and Pass, ECCC TR26-347; GIR retrieval blueprint.
// Mixed-radix encoding is used solely to count finite tuple images.
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let x=1n;for(let i=1;i<=j;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}

function prefix(n,r){let x=1n,s=1n;for(let j=1;j<=Math.min(n,r);j++){x=x*BigInt(n-j+1)/BigInt(j);s+=x;}return s;}

function log2(x){let bits=x.toString(2).length,shift=Math.max(0,bits-53);return Math.log2(Number(x>>BigInt(shift)))+shift;}

function ceilLog2(x){return x<=1n?0:(x-1n).toString(2).length;}

function screen(k,p,q){
  if(!Number.isSafeInteger(k)||k<1||k>65536||!Number.isSafeInteger(p)||!Number.isSafeInteger(q)||p<1||q<=2*p)throw Error("invalid screening parameters");
  const P=BigInt(p),Q=BigInt(q),K=BigInt(k),u=2*k,L=choose(u,k);
  // Target global advice delta=p/q with robust packet fraction delta/4.
  // Geographic distance <= delta*u/4 iff 4q(k-r-1)<=pk.
  const r=Math.max(0,k-1-Number(P*K/(4n*Q)));
  const H=prefix(u,r),packet=BigInt(u+1)*H,ok=4n*Q*packet<=P*L;
  return {k,p,q,r,capacityBits:log2(L),hintBits:log2(H),packetBits:log2(packet),feasible:ok,log2BudgetRatio:log2(packet)-log2(L)+Math.log2(4*q/p)};
}

function* keys(bits,r,start=0,mask=0n){yield mask;if(!r)return;for(let i=start;i<bits.length;i++)yield* keys(bits,r-1,i+1,mask|(1n<<BigInt(bits[i])));}

function image(weights,cap){
  let states=new Set([0n]);
  for(const w of weights.values()){
    if(w===0n)continue;
    const next=new Set(states);
    for(const v of states){next.add(v+w);if(next.size>cap)return null;}
    states=next;
  }
  return states;
}

function jointBlock(b,hints,u,r,{maxJointStates=4096,maxJointPairs=65536,maxJointCells=200000}={}){
  const mul=Array(u).fill(1n),right=Array(u).fill(1n);
  let cart=1n;
  for(const h of hints.values()){
    cart*=BigInt(h.full+1);
    for(let a=0;a<u;a++){mul[a]*=BigInt(h.left[a]+1);right[a]*=BigInt(h.full-h.left[a]+1);}
  }
  const fallback=()=>({full:cart,fullExact:false,left:mul,right,pairs:mul.map((x,a)=>x*(cart<right[a]?cart:right[a])),exact:Array(u).fill(false),encodedBits:null});
  if(!Number.isSafeInteger(maxJointStates)||maxJointStates<1||!Number.isSafeInteger(maxJointPairs)||maxJointPairs<0||!Number.isSafeInteger(maxJointCells)||maxJointCells<0)throw Error("invalid joint limits");
  // Bound mixed-radix storage and DP vector work before building the encoding.
  if(BigInt(hints.size)*BigInt(b.length+u+1)>BigInt(maxJointCells))return fallback();
  let radix=1n,place=new Map();
  for(const [U,h] of hints){place.set(U,radix);radix*=BigInt(h.full+1);}
  const total=new Map(),left=Array.from({length:u},()=>new Map()),rightWeights=Array.from({length:u},()=>new Map());
  const add=(map,v,w)=>map.set(v,(map.get(v)||0n)+w);
  for(const t of b){
    let comp=[];for(let a=0;a<u;a++)if(!((t.S>>BigInt(a))&1n))comp.push(a);
    let w=0n;for(const U of keys(comp,r))w+=place.get(U);
    add(total,t.v,w);
    for(let a=0;a<u;a++)add((t.S>>BigInt(a))&1n?rightWeights[a]:left[a],t.v,w);
  }
  const H=image(total,maxJointStates);
  const full=H?BigInt(H.size):cart;
  let L=[],R=[],pairs=[],exact=[];
  for(let a=0;a<u;a++){
    const l=image(left[a],maxJointStates),rr=image(rightWeights[a],maxJointStates);
    const lc=l?BigInt(l.size):mul[a],rc=rr?BigInt(rr.size):right[a];
    L.push(lc);R.push(rc);
    if(H&&l&&rr&&lc*rc<=BigInt(maxJointPairs)){
      let p=0n;for(const x of l)for(const y of rr)if(H.has(x+y))p++;
      pairs.push(p);exact.push(true);
    }else{
      pairs.push(lc*(full<rc?full:rc));exact.push(false);
    }
  }
  return {full,fullExact:!!H,left:L,right:R,pairs,exact,encodedBits:H?ceilLog2(full):null};
}

function makeHints(b,u,r){let hints=new Map();for(const t of b){let comp=[];for(let a=0;a<u;a++)if(!((t.S>>BigInt(a))&1n))comp.push(a);for(const U of keys(comp,r)){if(!hints.has(U))hints.set(U,{full:0,left:Array(u).fill(0)});let h=hints.get(U);h.full++;for(let a=0;a<u;a++)if(!((t.S>>BigInt(a))&1n))h.left[a]++;}}return hints;}

function bruteBlock(b,hints,u){
  const vars=[...new Set(b.map(t=>t.v))],H=new Set(),L=Array.from({length:u},()=>new Set()),R=Array.from({length:u},()=>new Set());
  const hk=[...hints.keys()];
  for(let mask=0;mask<(1<<vars.length);mask++){
    const h=hk.map(()=>0),l=Array.from({length:u},()=>hk.map(()=>0)),r=Array.from({length:u},()=>hk.map(()=>0));
    for(const t of b)if((mask>>vars.indexOf(t.v))&1)for(let j=0;j<hk.length;j++)if(!(t.S&hk[j])){h[j]++;for(let a=0;a<u;a++)((t.S>>BigInt(a))&1n?r:l)[a][j]++;}
    H.add(h.join(","));for(let a=0;a<u;a++){L[a].add(l[a].join(","));R[a].add(r[a].join(","));}
  }
  let pairs=L.map((l,a)=>{let c=0n;for(const x of l)for(const y of R[a]){const s=x.split(",").map((z,j)=>Number(z)+Number(y.split(",")[j])).join(",");if(H.has(s))c++;}return c;});
  return {full:BigInt(H.size),left:L.map(x=>BigInt(x.size)),right:R.map(x=>BigInt(x.size)),pairs};
}

function selfTestJoint(){
  const assert=(b,s)=>{if(!b)throw Error(s);};
  for(let k=1;k<=9;k++)for(let p of [1,2,3]){let q=8;let s=screen(k,p,q);let feasible=false;for(let r=0;r<k;r++)if(4*q*(k-r-1)<=p*k&&BigInt(4*q*(2*k+1))*prefix(2*k,r)<=BigInt(p)*choose(2*k,k))feasible=true;assert(s.feasible===feasible,"screen matches exhaustive");}
  const slots=[3n,5n,6n,9n,10n,12n];
  for(let seed=0;seed<64;seed++)for(let r=0;r<=1;r++){
    const b=slots.filter((_,i)=>(seed>>i)&1).map((S,i)=>({S,v:(i+seed)%3}));if(!b.length)continue;
    let h=makeHints(b,4,r),j=jointBlock(b,h,4,r),ref=bruteBlock(b,h,4);
    assert(j.fullExact&&j.exact.every(Boolean),"exact");
    assert(j.full===ref.full,"full");for(let a=0;a<4;a++){assert(j.left[a]===ref.left[a]&&j.right[a]===ref.right[a],"sides");assert(j.pairs[a]===ref.pairs[a],"pairs");}
    for(const lim of [{maxJointStates:1},{maxJointPairs:0},{maxJointCells:0}]){
      let f=jointBlock(b,h,4,r,lim);assert(f.full>=ref.full,"fallback full");assert(f.pairs.every((x,a)=>x>=ref.pairs[a]),"fallback pairs");
    }
  }
  return "126 occupied-block cases, repeated variables, direct tuple-image oracle; fallback upper bounds; 27 binomial screens against exhaustive cutoff search";
}
export {screen,jointBlock,selfTestJoint};
