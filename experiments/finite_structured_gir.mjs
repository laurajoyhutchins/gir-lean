// Actual two-local CNF cluster factors in the experimental quotient algebra.
// Independent reference implementation, not Lean qualified.
// Advice is fixed for a run; adviceLocal supplies the local fibre indicator.
// Selection bits are scoped only to the two clusters touched by a remote incidence.
import {pathToFileURL} from "node:url";
import {algebra,eliminate,coversDegree} from "./finite_structured_contraction.mjs";
function prefixCount(n,c){
 let t=1n,z=1n;
 for(let j=1;j<=Math.min(n,c);j++){t=t*BigInt(n-j+1)/BigInt(j);z+=t;}
 return z;
}

function* localMasks(n,c){
 const word=Array(n).fill("0");
 function* visit(start,left){
  yield word.join("");
  if(!left)return;
  for(let j=start;j<n;j++){word[j]="1";yield* visit(j+1,left-1);word[j]="0";}
 }
 yield* visit(0,Math.min(n,c));
}

function buildAxis(input,caps,axis,order,limits,algebra,eliminate){
 const {addresses,predicates,g,adviceLocal}=input,u=caps.length,n=addresses.length;
 const {maxLocalScope=256,maxLocalVariables=20,maxLocalVisits=1000000,maxTableEntries=1048576}=limits||{};
 const A=algebra(caps,axis,order),clusters=Array.from({length:g},()=>({vs:[],preds:[],remote:[],scope:new Set()}));
 for(let v=0;v<n;v++)clusters[addresses[v][axis]].vs.push(v);
 let id=0;
 for(const pred of predicates){
  const s=pred.address[axis],lits=[];
  for(const lit of pred.lits){
   let local=[],remote=[],dest=addresses[lit.target][axis];
   for(const term of lit.terms){
    const actual=addresses[term.v];
    if(actual.some((c,a)=>c!==pred.address[a]&&c!==addresses[lit.target][a]))throw Error("two-local violation");
    const exponent=actual.map((c,a)=>Number(c!==pred.address[a]));
    if(term.c!==0n)(exponent[axis]?remote:local).push({...term,exponent});
   }
   const e={...lit,local,remote,id:id++};lits.push(e);
   if(remote.length){
    if(s===dest)throw Error("remote destination");
    clusters[s].scope.add(e.id);clusters[dest].scope.add(e.id);clusters[dest].remote.push(e);
   }
  }
  clusters[s].preds.push(lits);
 }
 let visits=0,fs=[],maxScope=0;
 const constant=c=>A.project(Array(u).fill(0),c);
 const negate=p=>new Map([...p].map(([k,c])=>[k,-c]));
 function termSum(ts,x){let z=A.zero();for(const t of ts)if(x[t.v])z=A.add(z,A.project(t.exponent,t.c));return z;}
 for(let s=0;s<g;s++){
  const cl=clusters[s],scope=[...cl.scope].sort((a,b)=>a-b);
  maxScope=Math.max(maxScope,scope.length);
  if(scope.length>maxLocalScope||cl.vs.length>maxLocalVariables||cl.vs.length>52)return {status:"excluded",reason:"local scope cap",visits,maxScope};
  const masks=prefixCount(scope.length,caps[axis]),assignments=2**cl.vs.length;
  if(BigInt(visits)+masks*BigInt(assignments)>BigInt(maxLocalVisits))return {status:"excluded",reason:"local visit cap",visits,maxScope};
  const rows=new Map(),x=new Uint8Array(n),loc=new Map(scope.map((v,i)=>[v,i]));
  for(const key of localMasks(scope.length,caps[axis])){
   const selected=e=>e.remote.length&&key[loc.get(e.id)]==="1";
   let sum=A.zero();
   for(let y=0;y<assignments;y++){
    visits++;
    for(let j=0;j<cl.vs.length;j++)x[cl.vs[j]]=Math.floor(y/2**j)%2;
    if(!adviceLocal(axis,s,x))continue;
    let z=A.unit();
    for(const p of cl.preds){
     let product=A.unit(),any=false;
     for(const e of p){
      if(selected(e)){any=true;continue;}
      const L=A.add(constant(e.constant),termSum(e.local,x));
      product=A.mul(product,e.positive?A.add(A.unit(),negate(L)):L);
     }
     z=A.mul(z,any?negate(product):A.add(A.unit(),negate(product)));
    }
    for(const e of cl.remote)if(selected(e)){
     let R=termSum(e.remote,x);if(e.positive)R=negate(R);
     z=A.mul(z,R);
    }
    sum=A.add(sum,z);
   }
   if(sum.size)rows.set(key,sum);
  }
  fs.push({vars:scope,rows});
 }
 const out=eliminate(fs,A,{maxTableEntries});return {...out,visits,maxScope};
}

function referenceAxis(input,caps,axis,order,algebra){
 const A=algebra(caps,axis,order),{addresses,predicates,g,adviceLocal}=input,n=addresses.length,u=caps.length;
 const negate=p=>new Map([...p].map(([k,c])=>[k,-c]));
 let p=A.zero(),x=new Uint8Array(n);
 for(let m=0;m<2**n;m++){
  for(let v=0;v<n;v++)x[v]=Math.floor(m/2**v)%2;
  if(Array.from({length:g},(_,s)=>s).some(s=>!adviceLocal(axis,s,x)))continue;
  let z=A.unit();
  for(const pred of predicates){
   let prod=A.unit();
   for(const e of pred.lits){
    let Z=A.project(Array(u).fill(0),e.constant);
    for(const t of e.terms)if(x[t.v])Z=A.add(Z,A.project(addresses[t.v].map((c,a)=>Number(c!==pred.address[a])),t.c));
    prod=A.mul(prod,e.positive?A.add(A.unit(),negate(Z)):Z);
   }
   z=A.mul(z,A.add(A.unit(),negate(prod)));
  }
  p=A.add(p,z);
 }
 return A.observe(p);
}

function degreeBound(input){
 return input.predicates.reduce((d,p)=>d+p.lits.reduce((s,e)=>s+Math.max(0,...e.terms.filter(t=>t.c!==0n).map(t=>input.addresses[t.v].reduce((c,v,a)=>c+Number(v!==p.address[a]),0))),0),0);
}

function selfTestGIR(algebra,eliminate,coversDegree){
 let cases=0,owned=0;
 for(let n=0;n<=9;n++)for(let c=0;c<=n;c++){
  const m=[...localMasks(n,c)];if(BigInt(m.length)!==prefixCount(n,c)||new Set(m).size!==m.length||m.some(x=>x.length!==n||[...x].filter(y=>y==="1").length>c))throw Error("local prefix masks");
 }
 for(let seed=1;seed<=80;seed++){
  let st=seed;function rnd(n){st=(Math.imul(st,1664525)+1013904223)>>>0;return (st>>>8)%n;}
  const n=2+2*rnd(3),u=2+rnd(2),g=2+rnd(2);
  const addresses=Array.from({length:n/2},()=>Array.from({length:u},()=>rnd(g))).flatMap(a=>[a,a]);
  const cnf=Array.from({length:rnd(6)},()=>({address:Array.from({length:u},()=>rnd(g)),lits:Array.from({length:rnd(4)},()=>({target:rnd(n),positive:!!rnd(2),paired:!!rnd(2)}))}));
  const pairs=[...new Set(cnf.flatMap(p=>p.lits.filter(e=>e.paired).map(e=>e.target>>1)))],advice=Array(pairs.length).fill(0);
  const adviceLocal=(a,s,x)=>pairs.every((v,i)=>addresses[2*v][a]!==s||x[2*v]+x[2*v+1]===advice[i]);
  const input={addresses,g,adviceLocal,predicates:[]};let total=0n,refCount=0n;
  for(let m=0;m<2**n;m++)if(cnf.every(p=>p.lits.some(e=>Boolean((m>>e.target)&1)===e.positive)))refCount++;
  for(let m=0;m<3**pairs.length;m++){
   for(let i=0;i<pairs.length;i++)advice[i]=Math.floor(m/3**i)%3;
   input.predicates=cnf.map(p=>({address:p.address,lits:p.lits.map(e=>e.paired?{...e,constant:BigInt(advice[pairs.indexOf(e.target>>1)]),terms:[{v:e.target^1,c:-1n}]}:{...e,constant:0n,terms:[{v:e.target,c:1n}]})}));
   const degree=degreeBound(input),caps=Array(u).fill(0);
   for(let i=0;i<Math.max(0,degree-u+1);i++)caps[(i+seed)%u]++;
   if(!coversDegree(caps,degree))throw Error("degree");
   const order=Array.from({length:u},(_,i)=>u-1-i);
   for(const axis of order){
    const out=buildAxis(input,caps,axis,order,{},algebra,eliminate);
    if(out.status!=="computed"||out.value!==referenceAxis(input,caps,axis,order,algebra))throw Error("actual CNF owned expansion");
    total+=out.value;owned++;
   }
  }
  if(total!==refCount)throw Error("end to end reference count");cases++;
 }
 return {cases,owned};
}

function chain(n,algebra,eliminate){
 if(!Number.isSafeInteger(n)||n<1||n>128)throw Error("chain size cap");
 const u=2,g=n,addresses=Array.from({length:n},(_,v)=>[v,v]),predicates=Array.from({length:n-1},(_,i)=>({address:addresses[i],lits:[i,i+1].map(v=>({target:v,positive:true,constant:0n,terms:[{v,c:1n}]}))}));
 const input={addresses,predicates,g,adviceLocal:()=>true};
 const out=buildAxis(input,[n-1,n-1],0,[0,1],{},algebra,eliminate);
 let x=1n,y=2n;for(let i=1;i<n;i++){let z=x+y;x=y;y=z;}
 if(out.status!=="computed"||out.value!==y)throw Error("chain count");
 return {n,count:out.value,globalMasks:1n<<BigInt(n-1),localVisits:out.visits,stats:out.stats,maxScope:out.maxScope};
}
export {buildAxis,referenceAxis,degreeBound,selfTestGIR,chain,localMasks,prefixCount};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const result=process.argv[2]==="--chain"?chain(Number(process.argv[3]||64),algebra,eliminate):selfTestGIR(algebra,eliminate,coversDegree);
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
