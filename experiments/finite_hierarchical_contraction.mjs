// Fine-grained occupied-block GIR contraction in the ownership quotient.
// Shared original Boolean witness bits, projected linear-row cancellation,
// literal/remote/clause-switch factors, deterministic width plan and indexed joins.
// Experimental; no Lean or operational time qualification.
import {pathToFileURL} from "node:url";
import {layout} from "./finite_interface_width.mjs";
import {regularFixture} from "./practical_resource_gate.mjs";
import {algebra} from "./finite_structured_contraction.mjs";
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}

function popcount(x){let z=0;while(x){x&=x-1n;z++;}return z;}

function prefixRow(p,b,t,A){
 const coeffs=new Map(),neg=p=>new Map([...p].map(([k,c])=>[k,-c]));
 function add(v,q){const z=A.add(coeffs.get(v)||A.zero(),q);if(z.size)coeffs.set(v,z);else coeffs.delete(v);}
 for(const z of b.slots){
  const m=popcount(t.S&~z.S);
  const h=m===0?1n:m<=p.r?0n:(p.r%2?-1n:1n)*choose(m-1,p.r);
  if(!h)continue;
  add(z.v,A.project(Array(p.u).fill(0),h));
  if(m>p.r){
   const e=p.vars[z.v].map((c,a)=>Number(c!==t.y[a]));
   if(p.vars[z.v].some((c,a)=>c!==t.y[a]&&c!==p.vars[t.v][a]))throw Error("two-local");
   add(z.v,A.project(e,-h));
  }
 }
 return coeffs;
}

function descriptors(p,clauses,axis,caps,order,algebra,{mode="split"}={}){
 if(!["split","direct"].includes(mode))throw Error("mode");
 const A=algebra(caps,axis,order),byId=new Map(),n=p.n;
 for(const b of p.blocks)for(const t of b.slots){
  if(byId.has(t.id))throw Error("duplicate incidence");
  const row=prefixRow(p,b,t,A),local=new Map(),remote=new Map();
  for(const [v,q] of row){
   let l=A.zero(),r=A.zero();
   for(const [key,c] of q){const j=Number(key.split(",").at(-1));if(j===0)l.set(key,c);else if(j===1)r.set(key,c);else throw Error("linear degree");}
   if(l.size)local.set(v,l);if(r.size)remote.set(v,r);
  }
  byId.set(t.id,{target:t.v,local,remote,row});
 }
 if(byId.size!==clauses.reduce((s,c)=>s+c.length,0))throw Error("incidence count");
 let id=0,descs=[],next=n;
 const neg=p=>new Map([...p].map(([k,c])=>[k,-c]));
 function sum(terms,x){let z=A.zero();for(const [v,q] of terms)if(x(v))z=A.add(z,q);return z;}
 function push(vars,evalRow,kind){descs.push({vars:[...new Set(vars)].sort((a,b)=>a-b),evalRow,kind});}
 for(const clause of clauses){
  const rows=clause.map(l=>{const r=byId.get(id++);if(!r||r.target!==Math.abs(l)-1)throw Error("incidence identity");return {...r,positive:l>0};});
  if(mode==="direct"){
   push(rows.flatMap(r=>[...r.row.keys()]),x=>{
    let z=A.unit();for(const r of rows){const q=sum(r.row,x);z=A.mul(z,r.positive?A.add(A.unit(),neg(q)):q);}
    return A.add(A.unit(),neg(z));
   },"clause");continue;
  }
  const b=next++;push([b],x=>x(b)?neg(A.unit()):A.unit(),"clause-switch");
  for(const r of rows){
   // No remote selection when the projected remote polynomial is zero.
   const j=r.remote.size?next++:null;
   push([b,...(j===null?[]:[j]),...r.local.keys()],x=>{
    const selected=j!==null&&x(j);
    if(!x(b))return selected?A.zero():A.unit();
    if(selected)return A.unit();
    const q=sum(r.local,x);return r.positive?A.add(A.unit(),neg(q)):q;
   },"local-literal");
   if(j!==null)push([j,...r.remote.keys()],x=>{if(!x(j))return A.unit();const q=sum(r.remote,x);return r.positive?neg(q):q;},"remote-literal");
  }
 }
 // Every original bit must be summed exactly once, including unused variables.
 const used=new Set(descs.flatMap(d=>d.vars));
 for(let v=0;v<n;v++)if(!used.has(v))push([v],()=>A.unit(),"free-bit");
 return {A,descs,variables:next,auxiliaries:next-n};
}

function planScopes(scopes,{order=null,priority=null}={}){
 const graph=new Map();
 for(const scope of scopes){for(const v of scope){if(!graph.has(v))graph.set(v,new Set());for(const w of scope)if(v!==w)graph.get(v).add(w);}}
 const seq=[],widths=[];let peak=0,work=0n;
 while(graph.size){
  let v;
  if(order){v=order[seq.length];if(!graph.has(v))throw Error("invalid plan");}
  else{
   let best=null;
   for(const [x,ns] of graph){const p=priority?priority(x):0;if(!best||p<best[0]||(p===best[0]&&(ns.size<best[1]||(ns.size===best[1]&&x<best[2]))))best=[p,ns.size,x];}
   v=best[2];
  }
  const ns=[...graph.get(v)],w=ns.length+1;peak=Math.max(peak,w);widths.push(w);work+=1n<<BigInt(w);seq.push(v);
  for(const a of ns){graph.get(a).delete(v);for(const b of ns)if(a!==b)graph.get(a).add(b);}
  graph.delete(v);
 }
 if(order&&order.length!==seq.length)throw Error("plan length");
 return {order:seq,widths,peak,work};
}

function execute(descs,A,plan,{maxScope=20,maxRows=1048576,maxRowEvaluations=10000000,maxTerms=2000000}={}){
 const cap=BigInt(maxRowEvaluations),stats={initialRows:0,peakRows:0,peakScope:0,peakTerms:0,rowEvaluations:0n,matchedPairs:0n,eliminated:0};
 function excluded(reason){return {status:"excluded",reason,stats};}
 function check(f){let terms=0;for(const p of f.rows.values())terms+=p.size;stats.peakRows=Math.max(stats.peakRows,f.rows.size);stats.peakScope=Math.max(stats.peakScope,f.vars.length);stats.peakTerms=Math.max(stats.peakTerms,terms);return f.rows.size<=maxRows&&terms<=maxTerms;}
 let fs=[];
 for(const d of descs){
  if(d.vars.length>maxScope||d.vars.length>52)return excluded("initial scope cap");
  const count=1n<<BigInt(d.vars.length);if(stats.rowEvaluations+count>cap)return excluded("row evaluation cap");
  const rows=new Map(),index=new Map(d.vars.map((v,i)=>[v,i]));
  for(let m=0;m<Number(count);m++){
   const key=d.vars.map((_,i)=>String(Math.floor(m/2**i)%2)).join("");
   const p=d.evalRow(v=>{if(!index.has(v))throw Error("scope omission");return key[index.get(v)]==="1";});
   stats.rowEvaluations++;if(p.size)rows.set(key,p);
  }
  const f={vars:d.vars,rows};stats.initialRows+=rows.size;if(!check(f))return excluded("initial row/term cap");fs.push(f);
 }
 function join(a,b){
  const vars=[...new Set([...a.vars,...b.vars])].sort((x,y)=>x-y);
  if(vars.length>maxScope)return null;
  const ai=a.vars.map(v=>vars.indexOf(v)),bi=b.vars.map(v=>vars.indexOf(v)),common=a.vars.map((v,i)=>[i,b.vars.indexOf(v)]).filter(x=>x[1]>=0);
  const buckets=new Map();for(const [key,p] of b.rows){const k=common.map(([,i])=>key[i]).join("");if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push([key,p]);}
  const rows=new Map();let terms=0;
  for(const [ak,p] of a.rows){const k=common.map(([i])=>ak[i]).join("");for(const [bk,q] of buckets.get(k)||[]){
   if(++stats.matchedPairs>cap)return null;
   const z=A.mul(p,q);if(!z.size)continue;
   const v=Array(vars.length);ai.forEach((j,i)=>v[j]=ak[i]);bi.forEach((j,i)=>v[j]=bk[i]);
   rows.set(v.join(""),z);terms+=z.size;if(rows.size>maxRows||terms>maxTerms)return null;
  }}
  const f={vars,rows};check(f);return f;
 }
 for(const v of plan.order){
  const incident=fs.filter(f=>f.vars.includes(v)).sort((a,b)=>a.rows.size-b.rows.size);
  fs=fs.filter(f=>!f.vars.includes(v));if(!incident.length)throw Error("missing variable");
  let f=incident[0];for(const q of incident.slice(1)){f=join(f,q);if(!f)return excluded("join scope/row/term/work cap");}
  const i=f.vars.indexOf(v),rows=new Map();
  for(const [k,p] of f.rows){const key=k.slice(0,i)+k.slice(i+1),z=A.add(rows.get(key)||A.zero(),p);if(z.size)rows.set(key,z);else rows.delete(key);}
  const q={vars:f.vars.filter(x=>x!==v),rows};if(!check(q))return excluded("projection cap");fs.push(q);stats.eliminated++;
 }
 let p=A.unit();for(const f of fs){if(f.vars.length)throw Error("incomplete plan");p=A.mul(p,f.rows.get("")||A.zero());}
 return {status:"computed",value:A.observe(p),polynomial:p,stats};
}

function reference(p,clauses,axis,caps,order,algebra){
 const A=algebra(caps,axis,order),rows=new Map(),neg=q=>new Map([...q].map(([k,c])=>[k,-c]));
 // Independent original alternating disjointness-prefix decoder.
 for(const b of p.blocks)for(const t of b.slots){
  const terms=[];
  for(const z of b.slots){
   let h=0n;for(let U=t.S;;U=(U-1n)&t.S){if(popcount(U)<=p.r&&!(U&z.S))h+=popcount(U)%2?-1n:1n;if(!U)break;}
   terms.push({v:z.v,h,d:(t.S===z.S?1n:0n)-h,e:p.vars[z.v].map((c,a)=>Number(c!==t.y[a]))});
  }rows.set(t.id,terms);
 }
 let total=A.zero();
 for(let m=0;m<2**p.n;m++){
  let id=0,prod=A.unit();
  for(const c of clauses){let q=A.unit();for(const l of c){let Z=A.zero();for(const t of rows.get(id++))if(Math.floor(m/2**t.v)%2){Z=A.add(Z,A.project(Array(p.u).fill(0),t.h));Z=A.add(Z,A.project(t.e,t.d));}q=A.mul(q,l>0?A.add(A.unit(),neg(Z)):Z);}prod=A.mul(prod,A.add(A.unit(),neg(q)));}
  total=A.add(total,prod);
 }return total;
}

function remoteFixture(seed){
 const u=4,g=2,k=2,r=0,slots=[3n,5n,9n,6n,10n,12n],vars=slots.map(S=>Array.from({length:u},(_,a)=>Number((S>>BigInt(a))&1n)));
 const b={left:[0,0,0,0],right:[1,1,1,1],slots:slots.map((S,v)=>({v,S,y:vars[v].map(x=>1-x),id:v}))};
 // All six slots share one block. Each target has nonzero distance-two reads.
 const clauses=slots.map((_,v)=>[(((seed>>(v%6))&1)?-1:1)*(v+1)]);
 // Add a second block using the same variable bits and same predicate addresses.
 const b2={...b,slots:b.slots.map(t=>({...t,id:t.id+6}))};
 for(let v=0;v<6;v++)clauses.push([(((seed>>((v+2)%6))&1)?-1:1)*(v+1)]);
 return {p:{n:6,g,k,r,u,M:12,vars,blocks:[b,b2],degree:24,cutoff:6},clauses};
}

function selfTest(layout,algebra){
 let formulas=0,axes=0,remoteAxes=0,nonfirstNonzero=0,comparisons=0,peak=0;
 for(let seed=1;seed<=80;seed++){
  let p,clauses;
  if(seed<=40){({p,clauses}=remoteFixture(seed));}
  else{
   let st=seed;const rnd=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;};
   const n=3+rnd(5),g=2+rnd(3),k=1+rnd(2),r=rnd(k),pool=Array.from({length:n},(_,i)=>i+1).flatMap(v=>[v,v,v]);clauses=[];
   while(pool.length&&clauses.length<7){const c=[];for(let j=0,jj=1+rnd(3);j<jj&&pool.length;j++){const v=pool.splice(rnd(pool.length),1)[0];c.push(rnd(2)?v:-v);}clauses.push(c);}if(seed%9===0)clauses.push([]);
   p=layout(n,clauses,g,k,r,["type","plurality","spread"][seed%3]);
  }
  const caps=Array(p.u).fill(p.cutoff),order=Array.from({length:p.u},(_,i)=>p.u-1-i);
  let total=0n,brute=0n;
  for(let m=0;m<2**p.n;m++)if(clauses.every(c=>c.some(l=>!!(Math.floor(m/2**(Math.abs(l)-1))%2)===(l>0))))brute++;
  for(const axis of order){
   const ref=reference(p,clauses,axis,caps,order,algebra);
   let observed;
   for(const mode of ["direct","split"]){
    const d=descriptors(p,clauses,axis,caps,order,algebra,{mode}),plan=planScopes(d.descs.map(x=>x.vars));
    const replay=planScopes(d.descs.map(x=>x.vars),{order:plan.order});
    if(replay.peak!==plan.peak||replay.work!==plan.work)throw Error("plan replay");
    const out=execute(d.descs,d.A,plan);
    if(out.status!=="computed"||out.polynomial.size!==ref.size||[...ref].some(([k,v])=>out.polynomial.get(k)!==v))throw Error("coefficient identity "+seed+" "+axis+" "+mode+" "+out.reason);
    if(mode==="split"&&d.descs.some(x=>x.kind==="remote-literal"))remoteAxes++;
    observed=out.value;comparisons++;peak=Math.max(peak,out.stats.peakRows);
   }
   if(axis!==order[0]&&observed!==0n)nonfirstNonzero++;
   total+=observed;axes++;
  }
  if(total!==brute)throw Error("count identity "+seed);formulas++;
 }
 return {formulas,axes,remoteAxes,nonfirstNonzero,comparisons,peakRows:peak};
}

function benchmark(layout,algebra,regularFixture,n=1000){
 const results=[];
 for(const seed of [42,123]){
  const clauses=regularFixture(n,seed);
  for(const g of [32,64,128]){
   const p=layout(n,clauses,g,1,0,"plurality"),caps=Array(p.u).fill(p.cutoff);
   const row={seed,g,cutoff:p.cutoff};
   for(const mode of ["direct","split"]){
    const d=descriptors(p,clauses,0,caps,[0,1],algebra,{mode}),plan=planScopes(d.descs.map(x=>x.vars));
    row[mode]={initial:Math.max(0,...d.descs.map(x=>x.vars.length)),peak:plan.peak,auxiliaries:d.auxiliaries,work:plan.work};
   }
   row.plainCNFPeak=planScopes(clauses.map(c=>[...new Set(c.map(l=>Math.abs(l)-1))])).peak;
   results.push(row);
  }
 }
 return results;
}
function chainBenchmark(layout,algebra,n=1000){
 if(!Number.isSafeInteger(n)||n<1||n>10000)throw Error("chain size");
 const clauses=Array.from({length:n-1},(_,i)=>[i+1,i+2]),p=layout(n,clauses,64,1,0,"plurality");
 const caps=Array(p.u).fill(p.cutoff),order=caps.map((_,i)=>i),results=[];
 let a=1n,b=2n;for(let i=1;i<n;i++){const c=a+b;a=b;b=c;}
 for(const mode of ["direct","split"]){
  let value=0n,axes=[];
  for(const axis of order){
   const d=descriptors(p,clauses,axis,caps,order,algebra,{mode}),plan=planScopes(d.descs.map(x=>x.vars)),out=execute(d.descs,d.A,plan);
   if(out.status!=="computed")throw Error("chain excluded: "+out.reason);
   value+=out.value;axes.push({axis,peak:plan.peak,...out.stats});
  }
  if(value!==b)throw Error("chain count");
  results.push({mode,axes,count:value});
 }
 return {n,cutoff:p.cutoff,results};
}

export {descriptors,planScopes,execute,reference,remoteFixture,selfTest,benchmark,chainBenchmark};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2),result=args[0]==="--benchmark"?benchmark(layout,algebra,regularFixture,Number(args[1]||1000)):args[0]==="--chain"?chainBenchmark(layout,algebra,Number(args[1]||1000)):selfTest(layout,algebra);
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
