// Unified advice-witness and remote selection contraction, occupied block experiment.
// All witnesses use original Boolean variable bits and are shared across interfaces.
// This is an exact reference implementation, not a Lean or bit-cost theorem.
// Its witness encoding is not necessarily as compact as the scheduled hint packets.
import {pathToFileURL} from "node:url";
import {layout,interfaces} from "./finite_interface_width.mjs";
import {algebra,eliminate} from "./finite_structured_contraction.mjs";
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}

function popcount(x){let z=0;while(x){x&=x-1n;z++;}return z;}

function axisCount(p,clauses,axis,caps,order,{maxScope=18,maxLocalVisits=2000000,maxTableEntries=1048576}={},algebra,eliminate,interfaces){
 const n=p.n,u=p.u,g=p.g,A=algebra(caps,axis,order),net=interfaces(p,axis),byId=new Map(),cl=Array.from({length:g},()=>({vars:[],preds:[],remote:[],scope:new Set()}));
 const neg=p=>new Map([...p].map(([k,c])=>[k,-c]));
 const constant=c=>A.project(Array(u).fill(0),c);
 for(let v=0;v<n;v++)cl[p.vars[v][axis]].vars.push(v);
 for(const e of net.edges)for(const v of e.tags){cl[e.a].scope.add(v);cl[e.z].scope.add(v);}
 for(const b of p.blocks){
  let cross=b.left[axis]!==b.right[axis];
  for(const t of b.slots){
   const s=t.y[axis],dst=p.vars[t.v][axis],hints=new Map(),direct=new Map();
   for(const z of b.slots){
    const m=popcount(t.S&~z.S);
    const h=m===0?1n:m<=p.r?0n:(p.r%2?-1n:1n)*choose(m-1,p.r);
    if(h)hints.set(z.v,(hints.get(z.v)||0n)+h);
    if(m>p.r)direct.set(z.v,(direct.get(z.v)||0n)-h);
   }
   let local=[],remote=[];
   for(const [v,c] of direct)if(c){
    let e=p.vars[v].map((x,a)=>Number(x!==t.y[a]));
    if(p.vars[v].some((x,a)=>x!==t.y[a]&&x!==p.vars[t.v][a]))throw Error("nonlocal");
    (e[axis]?remote:local).push({v,c,e});
   }
   let row={...t,cross,hints,local,remote,selection:n+t.id};
   byId.set(t.id,row);
   if(remote.length){if(s===dst)throw Error("remote destination");cl[s].scope.add(row.selection);cl[dst].scope.add(row.selection);cl[dst].remote.push(row);}
  }
 }
 let id=0;
 for(const c of clauses){
  if(!c.length)return {status:"computed",value:0n,visits:0,stats:{peakRows:0}};
  let rows=c.map(l=>({...byId.get(id++),positive:l>0}));
  if(rows.some(t=>t.y[axis]!==rows[0].y[axis]))throw Error("predicate address");
  cl[rows[0].y[axis]].preds.push(rows);
 }
 // Remote signs come from the incidence positions.
 const signs=clauses.flat().map(l=>l>0);
 let visits=0,fs=[];
 function termSum(ts,x){let z=A.zero();for(const t of ts)if(x[t.v])z=A.add(z,A.project(t.e,t.c));return z;}
 for(let s=0;s<g;s++){
  const C=cl[s],scope=[...C.scope].sort((a,b)=>a-b),index=new Map(scope.map((v,i)=>[v,i]));
  if(scope.length>maxScope||C.vars.length>20)return {status:"excluded",reason:"scope cap"};
  const rows=new Map(),x=new Uint8Array(n);
  for(let m=0;m<2**scope.length;m++){
   const bit=v=>{if(!index.has(v))throw Error("missing scope");return Math.floor(m/2**index.get(v))%2;};
   if(scope.filter(v=>v>=n&&bit(v)).length>caps[axis])continue;
   let z=A.zero();
   // Only enumerate untagged local bits; tagged local bits are forced.
   const free=C.vars.filter(v=>!index.has(v));
   for(const v of C.vars)if(index.has(v))x[v]=bit(v);
   if(visits+2**free.length>maxLocalVisits)return {status:"excluded",reason:"visit cap"};
   for(let y=0;y<2**free.length;y++){
    visits++;
    for(let j=0;j<free.length;j++)x[free[j]]=Math.floor(y/2**j)%2;
    let prod=A.unit();
    for(const pred of C.preds){
     let q=A.unit(),any=false;
     for(const t of pred){
      if(t.remote.length&&bit(t.selection)){any=true;continue;}
      let hint=0n;for(const [v,c] of t.hints)if(t.cross?bit(v):x[v])hint+=c;
      let L=A.add(constant(hint),termSum(t.local,x));
      q=A.mul(q,t.positive?A.add(A.unit(),neg(L)):L);
     }
     prod=A.mul(prod,any?neg(q):A.add(A.unit(),neg(q)));
    }
    for(const t of C.remote)if(bit(t.selection)){
     let R=termSum(t.remote,x);if(signs[t.id])R=neg(R);
     prod=A.mul(prod,R);
    }
    z=A.add(z,prod);
   }
   if(z.size)rows.set(scope.map(v=>String(bit(v))).join(""),z);
  }
  fs.push({vars:scope,rows});
 }
 const out=eliminate(fs,A,{maxTableEntries});return {...out,visits};
}

function selfTestUnified(layout,algebra,eliminate,interfaces){
 let cases=0,axes=0,withRemote=0,withShared=0;
 for(let seed=1;seed<=100;seed++){
  let st=seed;const rnd=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return (st>>>8)%n;};
  const n=3+rnd(5),g=2+rnd(3),k=1+rnd(2),r=rnd(k);
  // Degree <=3, variable and predicate repetition allowed.
  let pool=Array.from({length:n},(_,i)=>i+1).flatMap(v=>[v,v,v]),cs=[];
  while(pool.length&&cs.length<8){
   let c=[];for(let j=0,jj=1+rnd(3);j<jj&&pool.length;j++){let v=pool.splice(rnd(pool.length),1)[0];c.push(rnd(2)?v:-v);}cs.push(c);
  }
  if(seed%17===0)cs.push([]);
  const p=layout(n,cs,g,k,r,["type","plurality","spread"][seed%3]),caps=Array(p.u).fill(p.cutoff),order=caps.map((_,a)=>a);
  let count=0n,ref=0n;
  for(let m=0;m<2**n;m++)if(cs.every(c=>c.some(l=>!!((m>>(Math.abs(l)-1))&1)===(l>0))))ref++;
  for(let a=0;a<p.u;a++){
   const net=interfaces(p,a);if(net.edges.some(e=>e.remote))withRemote++;
   if(net.edges.reduce((z,e)=>z+e.tags.length,0)>new Set(net.edges.flatMap(e=>e.tags)).size)withShared++;
   const out=axisCount(p,cs,a,caps,order,{},algebra,eliminate,interfaces);
   if(out.status!=="computed")throw Error("test excluded: "+JSON.stringify({seed,a,reason:out.reason}));
   count+=out.value;axes++;
  }
  if(count!==ref)throw Error("unified count mismatch "+seed+" "+count+" "+ref);
  cases++;
 }
 return {cases,axes,withRemote,withShared};
}
export {axisCount,selfTestUnified};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)
 console.log(selfTestUnified(layout,algebra,eliminate,interfaces));
