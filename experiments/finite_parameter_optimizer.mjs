// Independent finite experiment, not a Lean or machine-time theorem.
// Construction: Mazor and Pass, ECCC TR26-347; see blueprint/src/chapters/{retrieval,complexity}.tex.
// Exact BigInt loop counts. No full advice or assignment enumeration.
// Run: node experiments/finite_parameter_optimizer.mjs --test
// Run: node experiments/finite_parameter_optimizer.mjs --ring 30
// Run: node experiments/finite_parameter_optimizer.mjs input.json
// JSON input: {"n":12,"clauses":[[1,-2,3]],"search":{"gs":[2,3],"ks":[1,2]}}
// Only bounded occurrence (<=3) CNF; repeated incidences count separately.
// Radix is little-endian cyclic; balanced applies a bijective shear to radix digits.
// Slot order is lexicographic combinations, not asserted to match Lean's order.
// Split left side uses slot bit zero. Actual domains are independent coordinate intervals.
// Excluded candidates are NOT proved infeasible when excluded by evaluation limits.
import { readFileSync } from "node:fs";
import { screen, jointBlock, selfTestJoint } from "./finite_advice_domains.mjs";
import { crossAxis, selfTestCross } from "./finite_cross_block_advice.mjs";
import { balancePredicates, greedyBalance, selfTestPlacement } from "./finite_load_balance.mjs";
import { pathToFileURL } from "node:url";
function choose(n,j) {
  if(j<0||j>n)return 0n;
  j=Math.min(j,n-j);let v=1n;
  for(let i=1;i<=j;i++)v=v*BigInt(n-i+1)/BigInt(i);
  return v;
}

function prefix(n,r){let s=0n;for(let j=0;j<=Math.min(n,r);j++)s+=choose(n,j);return s;}

function log2(x){if(x<=0n)throw Error("positive count required");let bits=x.toString(2).length, shift=Math.max(0,bits-53);return Math.log2(Number(x>>BigInt(shift)))+shift;}

function width(x){return x===0?0:BigInt(x).toString(2).length;}

function validate(n,clauses){
  if(!Number.isSafeInteger(n)||n<0||n>1000000||!Array.isArray(clauses))throw Error("invalid n or clauses (n capped at 1000000)");
  let deg=new Uint8Array(n),M=0;
  for(const c of clauses){if(!Array.isArray(c)||c.length>3)throw Error("clause width >3");for(const l of c){if(!Number.isSafeInteger(l)||l===0||Math.abs(l)>n)throw Error("invalid literal");if(++deg[Math.abs(l)-1]>3)throw Error("requires occurrence degree <=3");M++;}}
  return M;
}

function address(i,g,u,order){
  let a=[];for(let j=0;j<u;j++){a.push(i%g);i=Math.floor(i/g);}
  if(order==="balanced")for(let j=1;j<u;j++)a[j]=(a[j]+a[0])%g;
  return a;
}

function* masks(bits,r,start=0,mask=0n){
  yield mask;if(r===0)return;
  for(let i=start;i<bits.length;i++)yield* masks(bits,r-1,i+1,mask|(1n<<BigInt(bits[i])));
}

function* slots(u,k,start=0,mask=0n){
  if(k===0){yield mask;return;}
  for(let i=start;i<=u-k;i++)yield* slots(u,k-1,i+1,mask|(1n<<BigInt(i)));
}

function popcount(x){let n=0;while(x){x&=x-1n;n++;}return n;}

function direct(k,r,S,T){let m=popcount(S&~T);return m<=r?0n:(r%2===0?-1n:1n)*choose(m-1,r);}

function estimate(n,clauses,{g,k,r,order="balanced",maxHintVisits=2000000,maxPairVisits=2000000,adviceBits=null,maxCluster=null,maxJointStates=4096,maxJointPairs=65536,maxJointCells=200000,cross=false,crossLimits={},placement="type",maxLoadBalancePredicates=256}){
  const M=validate(n,clauses);
  if(!Number.isSafeInteger(g)||g<2||g>128||!Number.isSafeInteger(k)||k<1||k>64||!Number.isSafeInteger(r)||r<0||r>=k||!["balanced","radix"].includes(order))throw Error("invalid parameters");
  if(!Number.isSafeInteger(maxHintVisits)||maxHintVisits<0||!Number.isSafeInteger(maxPairVisits)||maxPairVisits<0|| (adviceBits!==null&&(!Number.isSafeInteger(adviceBits)||adviceBits<0))||(maxCluster!==null&&(!Number.isSafeInteger(maxCluster)||maxCluster<0)))throw Error("invalid limits");
  if(!["type","load","greedy"].includes(placement)||!Number.isSafeInteger(maxLoadBalancePredicates)||maxLoadBalancePredicates<0)throw Error("invalid placement settings");
  const u=2*k,K=BigInt(g)**BigInt(u),L=choose(u,k),fullHints=prefix(u,r);
  const base={g,k,r,order,placement,u,K,L,fullHints,fullPacketBits:BigInt(u+1)*fullHints};
  const reject=(reason)=>({...base,status:"excluded",reason});
  if(BigInt(M)*prefix(k,r)>BigInt(maxHintVisits))return reject("hint visit limit");
  if(BigInt(n+clauses.length)*BigInt(u)>10000000n)return reject("address cell limit");
  const vars=Array.from({length:n},(_,i)=>address(i,g,u,order));
  let types=new Map(),pairs=new Map(),blocks=new Map(),slotCache=[],gen=slots(u,k);
  const slotAt=i=>{while(slotCache.length<=i){let t=gen.next();if(t.done)throw Error("slot capacity");slotCache.push(t.value);}return slotCache[i];};
  let load=Array.from({length:u},()=>new Array(g).fill(0));
  for(const v of vars)for(let a=0;a<u;a++)load[a][v[a]]++;
  let maxLoad=Math.max(...load.flat());
  if(maxCluster!==null&&maxLoad>maxCluster)return reject("cluster capacity");
  let colors=null,balanceStats=null;
  if(placement!=="type"){
    if(K>=BigInt(clauses.length))colors=clauses.map((_,i)=>i);
    else{
      if(placement==="load"&&clauses.length>maxLoadBalancePredicates)return reject("load balancing predicate limit");
      const predicates=clauses.map(c=>c.map(l=>vars[Math.abs(l)-1].join(",")));
      if(placement==="load"){const b=balancePredicates(predicates,Number(K));colors=b.colors;balanceStats=b.stats;}
      else colors=greedyBalance(predicates,Number(K));
    }
  }
  for(let ci=0;ci<clauses.length;ci++){
    const c=clauses[ci],ids=c.map(l=>Math.abs(l)-1),type=ids.map(i=>vars[i].join(",")).sort().join(";");
    const rank=types.get(type)||0;types.set(type,rank+1);
    const y=address(colors?colors[ci]:rank,g,u,order);
    for(const v of ids){
      const x=vars[v],pair=x.join(",")+";"+y.join(","),i=pairs.get(pair)||0;pairs.set(pair,i+1);
      const copy=BigInt(i)/L,S=slotAt(Number(BigInt(i)%L)),left=[],right=[];
      for(let a=0;a<u;a++){let swap=(S>>BigInt(a))&1n;left.push(swap?y[a]:x[a]);right.push(swap?x[a]:y[a]);}
      const key=copy+":"+left.join(",")+";"+right.join(",");
      if(!blocks.has(key))blocks.set(key,[]);
      blocks.get(key).push({v,y,S});
    }
  }
  let maxPairLoad=0;for(const p of pairs.values())maxPairLoad=Math.max(maxPairLoad,p);
  let pairVisits=0n;for(const b of blocks.values())pairVisits+=BigInt(b.length)**2n;
  if(pairVisits>BigInt(maxPairVisits))return reject("pair visit limit");
  let A=1n,B=Array(u).fill(1n),bits=0n,splitBits=Array(u).fill(0n),hintCount=0n,sumDegree=0n,maxDegree=0,nonzeroTerms=0n,remoteCounts=Array(u).fill(0);
  let jointA=1n,jointPairs=Array(u).fill(1n),jointFullExact=true,jointPairExact=Array(u).fill(true),jointPacketBits=0n;
  for(const b of blocks.values()){
    if(new Set(b.map(t=>t.S)).size!==b.length)throw Error("slot collision");
    let hints=new Map();
    for(const t of b){
      let comp=[];for(let a=0;a<u;a++)if(!((t.S>>BigInt(a))&1n))comp.push(a);
      for(const U of masks(comp,r)){
        if(!hints.has(U))hints.set(U,{full:0,left:Array(u).fill(0)});
        let h=hints.get(U);h.full++;
        for(let a=0;a<u;a++)if(!((t.S>>BigInt(a))&1n))h.left[a]++;
      }
    }
    const j=jointBlock(b,hints,u,r,{maxJointStates,maxJointPairs,maxJointCells});
    jointA*=j.full; jointFullExact&&=j.fullExact;
    if(j.encodedBits!==null)jointPacketBits+=BigInt(j.encodedBits);
    for(let a=0;a<u;a++){jointPairs[a]*=j.pairs[a];jointPairExact[a]&&=j.exact[a];}
    for(const h of hints.values()){
      hintCount++;A*=BigInt(h.full+1);bits+=BigInt(width(h.full));
      for(let a=0;a<u;a++){B[a]*=BigInt(h.left[a]+1);splitBits[a]+=BigInt(width(h.left[a]));}
    }
    if(adviceBits!==null&&bits>BigInt(adviceBits))return reject("advice budget");
    for(const t of b){
      let row=new Map();
      for(const z of b){let c=direct(k,r,t.S,z.S);if(c)row.set(z.v,(row.get(z.v)||0n)+c);}
      let d=0,remote=new Set();
      for(const [v,c] of row)if(c){
        let degree=0;nonzeroTerms++;
        for(let a=0;a<u;a++){
          if(vars[v][a]!==t.y[a]&&vars[v][a]!==vars[t.v][a])throw Error("two-local support");
          if(vars[v][a]!==t.y[a]){degree++;remote.add(a);}
        }
        if(degree>2*(k-r-1))throw Error("geographic locality");
        d=Math.max(d,degree);
      }
      sumDegree+=BigInt(d);maxDegree=Math.max(maxDegree,d);
      for(const a of remote)remoteCounts[a]++;
    }
  }
  const cutoff=Number((sumDegree+BigInt(u)-1n)/BigInt(u)),D=prefix(M,cutoff);
  const E=load.map(row=>row.reduce((s,v)=>s+(1n<<BigInt(v)),0n));
  const visits=A*D*B.reduce((s,b,a)=>s+b*E[a],0n);
  const prunedVisits=A*B.reduce((s,b,a)=>s+b*E[a]*prefix(remoteCounts[a],cutoff),0n);
  const jointVisits=D*jointPairs.reduce((s,b,a)=>s+b*E[a],0n);
  const jointPrunedVisits=jointPairs.reduce((s,b,a)=>s+b*E[a]*prefix(remoteCounts[a],cutoff),0n);
  let crossResult=null;
  if(cross){
    const axes=[];let crossVisits=0n,bucketVisits=0n,bucketPreparationVisits=0n;
    for(let a=0;a<u;a++){
      const x=crossAxis([...blocks.values()],vars,g,u,r,a,crossLimits);
      if(x.status==="excluded"){crossResult={status:"excluded",axis:a,reason:x.reason};break;}
      if(x.clusters.some((c,s)=>c.count>(1n<<BigInt(load[a][s]))))throw Error("cross-domain exceeds Boolean cube");
      const bucket=load[a].reduce((z,v,s)=>z+(1n<<BigInt(v))*(x.global/x.clusters[s].count),0n);
      crossVisits+=x.global*E[a];bucketVisits+=bucket;bucketPreparationVisits+=E[a];
      axes.push({...x,bucket});
    }
    if(crossResult===null)crossResult={status:"estimated",axes,visits:D*crossVisits,bucketVisits:D*bucketVisits,bucketPreparationVisits,log2Visits:log2(D*crossVisits),log2BucketVisits:log2(D*bucketVisits)};
  }
  return {...base,status:"estimated",maxPairLoad,balanceStats,crossResult,jointA,jointPairs,jointFullExact,jointPairExact,jointPacketBits:jointFullExact?jointPacketBits:null,jointVisits,jointPrunedVisits,log2JointVisits:log2(jointVisits),n,M,types:types.size,pairs:pairs.size,blocks:blocks.size,pairVisits,hintCount,bits,splitBits,A,B,maxLoad,load,sumDegree,maxDegree,nonzeroTerms,remoteCounts,cutoff,D,E,visits,prunedVisits,log2Visits:log2(visits),log2RelativeToAssignments:log2(visits)-n};
}

function optimize(n,clauses,{gs=[2,3,4],ks=[1,2,3,4,5,6],orders=["balanced","radix"],placements=["type"],objective="cartesian",...limits}={}){
  validate(n,clauses);if(!["cartesian","joint","cross","bucket"].includes(objective))throw Error("invalid objective");
  const score=c=>objective==="joint"?c.jointVisits:objective==="cross"?c.crossResult.visits:objective==="bucket"?c.crossResult.bucketVisits+c.crossResult.bucketPreparationVisits:c.visits;
  let candidates=[],excluded=[],best=null;
  for(const g of gs)for(const k of ks)for(const order of orders)for(const placement of placements)for(let r=0;r<k;r++){
    let c=estimate(n,clauses,{g,k,r,order,placement,...limits,cross:limits.cross||["cross","bucket"].includes(objective)});
    if(c.status==="excluded"){excluded.push(c);continue;}
    if(["cross","bucket"].includes(objective)&&c.crossResult.status==="excluded"){excluded.push({...c,status:"excluded",reason:c.crossResult.reason});continue;}
    candidates.push(c);
    if(!best||score(c)<score(best))best=c;
  }
  return {objective:objective+" local assignment visit model (bucket includes assignment indexing); not bit cost",best,candidates,excluded};
}

function fixture(n){return Array.from({length:n},(_,i)=>[i+1,(i+1)%n+1,(i+2)%n+1]);}

function selfTest(){
  const check=(b,s)=>{if(!b)throw Error("test: "+s);};
  for(let k=1;k<=4;k++)for(let r=0;r<k;r++){
    let all=[...slots(2*k,k)];check(BigInt(all.length)===choose(2*k,k),"slot count");
    for(const S of all)for(const T of all){
      let lo=0n;for(const U of masks(Array.from({length:2*k},(_,a)=>a).filter(a=>(S>>BigInt(a))&1n),r))if(!(U&T))lo+=popcount(U)%2?-1n:1n;
      check(lo+direct(k,r,S,T)===(S===T?1n:0n),"retrieval identity");
    }
  }
  for(const n of [0,1,3,9,20]){
    const c=estimate(n,fixture(n),{g:3,k:2,r:1,cross:true});
    check(c.status==="estimated","fixture accepted");
    check(c.load.every(row=>row.reduce((a,b)=>a+b,0)===n),"cluster partition");
    check(c.load.every(row=>Math.max(...row)-Math.min(...row)<=1),"balanced placement");
    check(c.A<=1n<<c.bits,"codec budget");
    check(c.B.every((b,a)=>b<=1n<<c.splitBits[a]),"split codec");
    check(c.sumDegree<=BigInt(c.u*c.cutoff),"support gate");
    check(c.prunedVisits<=c.visits,"pruning bound");
    check(c.jointA<=c.A&&c.jointVisits<=c.visits,"joint compression bound");
    check(c.jointPrunedVisits<=c.jointVisits,"joint pruning bound");
    check(c.crossResult.status==="estimated","cross domain");
    check(c.crossResult.bucketVisits<=c.crossResult.visits,"bucket visits");
    check(c.crossResult.axes.every((x,a)=>x.global<=1n<<BigInt(n)),"cross Boolean bound");
  }
  for(const placement of ["load","greedy"]){const p=estimate(20,fixture(20),{g:2,k:1,r:0,placement});check(p.status==="estimated","alternative placement");}
  const z=estimate(0,[],{g:2,k:1,r:0});check(z.A===1n&&z.D===1n&&z.visits===4n,"empty convention");
  const p=estimate(3,fixture(3),{g:2,k:2,r:1,maxHintVisits:0});check(p.status==="excluded","limit exclusion");
  const o=optimize(12,fixture(12),{gs:[2,3],ks:[1,2]});check(o.candidates.every(c=>c.visits>=o.best.visits),"minimum");
  return "passed: exhaustive slot identity k<=4; occupancy, balance, encoding, support, pruning, empty and limits; search minimum";
}
export { estimate, optimize, selfTest };
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const args=process.argv.slice(2);
  if(args[0]==="--test"){console.log(selfTest());console.log(selfTestJoint());console.log(selfTestCross());console.log(selfTestPlacement());}
  else if(args[0]==="--screen"){
    const p=Number(args[1]),q=Number(args[2]),ks=args.slice(3).map(Number);
    console.log(JSON.stringify(ks.map(k=>screen(k,p,q)),null,2));
  }
  else {
    const input=args[0]==="--ring"?{n:Number(args[1]),clauses:fixture(Number(args[1])),search:{objective:args[2]||"cartesian"}}:JSON.parse(readFileSync(args[0],"utf8"));
    console.log(JSON.stringify(optimize(input.n,input.clauses,input.search),(_,v)=>typeof v==="bigint"?v.toString():v,2));
  }
}
