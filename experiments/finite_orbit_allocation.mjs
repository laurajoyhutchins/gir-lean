// Swap-orbit template allocation, experimental GIR construction.
// Mazor and Pass (ECCC TR26-347): constant-weight retrieval and swap locality.
// Exact integer greedy potential and small finite allocations.
// The symbolic family size bound is proved in finite_symbolic_crossover.md.
// This implementation is capped; no universal machine-time or Lean claim.
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}

function popcount(x){let c=0;while(x){x&=x-1;c++;}return c;}

function centerFamily(k,d,q,{forceGreedy=false,maxOrientations=256,maxSteps=4096}={}){
  if(!Number.isSafeInteger(k)||k<1||k>64||!Number.isSafeInteger(d)||d<0||d>2*k||!Number.isSafeInteger(q)||q<2||q>65536)throw Error("invalid family parameters");
  let u=2*k,L=choose(u,k),N=1n<<BigInt(d),C=1n<<BigInt(u-d),m=2n*BigInt(q)**2n*BigInt(u+1)**2n;
  if(N>BigInt(maxOrientations))return {status:"excluded",reason:"orientation cap"};
  const n=Number(N),weights=Array.from({length:d+1},(_,i)=>choose(u-d,k-i));
  const verify=(load,count)=>load.every(x=>BigInt(q)*N*x>=BigInt(q-1)*BigInt(count)*L);
  if(!forceGreedy&&N<=m)return {status:"ok",centers:Array.from({length:n},(_,i)=>i),minSlots:L,steps:0};
  let load=Array(n).fill(0n),potential=Array(n).fill(1n),centers=[];
  for(let step=0;BigInt(step)<m&&step<maxSteps;step++){
    let best=-1,bestScore=-1n;
    for(let c=0;c<n;c++){
      let score=0n;
      for(let e=0;e<n;e++)score+=potential[e]*weights[popcount(e^c)];
      if(score>bestScore){bestScore=score;best=c;}
    }
    centers.push(best);
    for(let e=0;e<n;e++){let w=weights[popcount(e^best)];load[e]+=w;potential[e]*=BigInt(q)*C-w;}
    if(verify(load,centers.length))return {status:"ok",centers,minSlots:load.reduce((a,b)=>a<b?a:b),steps:step+1};
  }
  return {status:"excluded",reason:"template search cap"};
}

function* slots(u,k,start=0,mask=0n){if(!k){yield mask;return;}for(let i=start;i<=u-k;i++)yield* slots(u,k-1,i+1,mask|(1n<<BigInt(i)));}

function pairInfo(v,w){let lo=[],hi=[],diff=[],orientation=0;for(let i=0;i<v.length;i++){lo.push(Math.min(v[i],w[i]));hi.push(Math.max(v[i],w[i]));if(v[i]!==w[i]){if(v[i]>w[i])orientation|=1<<diff.length;diff.push(i);}}return {key:lo.join(",")+";"+hi.join(","),lo,hi,diff,orientation};}

function orientationOf(mask,diff){let bits=0;for(let j=0;j<diff.length;j++)if((mask>>BigInt(diff[j]))&1n)bits|=1<<j;return bits;}

function allocate(incidences,k,q,limits={}){
  const u=2*k,L=choose(u,k);
  if(u>20||L>100000n)return {status:"excluded",reason:"slot cap"};
  const families=new Map(),ranks=new Map(),used=new Set(),blocks=new Set(),placements=[];
  let masks=[...slots(u,k)],maxPair=0;
  for(const {v,w} of incidences){
    if(v.length!==u||w.length!==u)throw Error("width");
    let p=pairInfo(v,w),d=p.diff.length;
    if(!families.has(d))families.set(d,centerFamily(k,d,q,limits));
    let family=families.get(d);if(family.status!=="ok")return family;
    const key=p.key+":"+p.orientation,i=ranks.get(key)||0;ranks.set(key,i+1);maxPair=Math.max(maxPair,i+1);
    let allowed=[];
    for(let j=0;j<family.centers.length;j++)for(const S of masks)if((p.orientation^orientationOf(S,p.diff))===family.centers[j])allowed.push({j,S});
    if(BigInt(allowed.length)<family.minSlots||!allowed.length)throw Error("coverage");
    const copy=Math.floor(i/allowed.length),{j,S}=allowed[i%allowed.length],block=p.key+":"+j+":"+copy;
    const tag=block+":"+S;if(used.has(tag))throw Error("collision");used.add(tag);blocks.add(block);
    let center=family.centers[j],left=[...p.lo],right=[...p.hi];
    for(let z=0;z<d;z++)if((center>>z)&1){let a=p.diff[z];[left[a],right[a]]=[right[a],left[a]];}
    for(let a=0;a<u;a++){let swap=(S>>BigInt(a))&1n;if((swap?right[a]:left[a])!==v[a]||(swap?left[a]:right[a])!==w[a])throw Error("inverse swap");}
    placements.push({block,S,left,right});
  }
  const orbits=new Map();
  for(const {v,w} of incidences){let p=pairInfo(v,w);orbits.set(p.key,p.diff.length);}
  let orderedPairs=0n,templates=0n;
  for(const d of orbits.values()){orderedPairs+=1n<<BigInt(d);templates+=BigInt(families.get(d).centers.length);}
  if(BigInt(q-1)*BigInt(blocks.size)*L>BigInt(q)*orderedPairs*BigInt(maxPair)+BigInt(q-1)*templates*L)throw Error("capacity");
  return {status:"ok",placements,blockCount:blocks.size,maxPair,orderedPairs,templates,capacity:BigInt(blocks.size)*L};
}

function selfTestOrbit(){
  let tests=0,compressed=0,allocations=0;
  for(let k=1;k<=4;k++)for(let d=0;d<=2*k;d++)for(let q of [2,4,8]){
    let a=centerFamily(k,d,q,{forceGreedy:true});
    if(a.status!=="ok")throw Error("family test");
    let L=choose(2*k,k),N=1n<<BigInt(d);
    for(let e=0;e<Number(N);e++){
      let n=a.centers.reduce((s,c)=>s+choose(2*k-d,k-popcount(e^c)),0n);
      if(BigInt(q)*N*n<BigInt(q-1)*BigInt(a.centers.length)*L)throw Error("lower coverage");
    }
    if(a.centers.length<Number(N))compressed++;
    tests++;
  }
  for(let seed=1;seed<=60;seed++){
    let x=seed;function rnd(n){x=(Math.imul(x,1664525)+1013904223)>>>0;return (x>>>8)%n;}
    let k=1+rnd(3),u=2*k,g=2+rnd(3),inc=[];
    for(let i=0;i<20;i++){
      let v=Array.from({length:u},()=>rnd(g)),w=Array.from({length:u},()=>rnd(g));
      inc.push({v,w});if(i%3===0)inc.push({v,w});
    }
    let a=allocate(inc,k,4,{forceGreedy:true});if(a.status!=="ok"||a.placements.length!==inc.length)throw Error("allocation test");
    allocations++;
  }
  return {templateCases:tests,compressedCases:compressed,allocationCases:allocations};
}
export {centerFamily,allocate,selfTestOrbit};
