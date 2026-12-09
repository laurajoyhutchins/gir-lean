// Mixed compact-hint/Boolean factor network in the ownership quotient.
// Experimental reference; exact finite domains, no Lean or bit-time qualification.
import {sideMeasurements} from "./finite_side_marginals.mjs";
import {projectedBasis} from "./finite_projected_lattice.mjs";
import {algebra} from "./finite_structured_contraction.mjs";
import {layout} from "./finite_interface_width.mjs";
import {reference,remoteFixture} from "./finite_hierarchical_contraction.mjs";
import {regularFixture} from "./practical_resource_gate.mjs";
import {pathToFileURL} from "node:url";
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}
function choose(n,k){let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}
function build(p,clauses,axis,caps,order,{policy="hybrid",threshold=4,maxHintRequests=100000,blockPolicies=null,basisLimits={maxCells:200000,maxBits:128,maxWeight:4096}}={}){
 if(!["boolean","hint","hybrid","projected","basis","marginal","single","reduced"].includes(policy)||!Number.isSafeInteger(threshold)||threshold<1)throw Error("policy");
 const A=algebra(caps,axis,order),domains=Array.from({length:p.n},()=>[0,1]),factors=[],byId=new Map(),cache=new Map();
 const zero=Array(p.u).fill(0),neg=q=>new Map([...q].map(([k,c])=>[k,-c]));
 let hintBlocks=0,booleanBlocks=0,projectedBlocks=0,hintRequests=0,sharedSums=0,maxDomain=2,projectedGroups=0,basisBlocks=0,basisRefusals=0,basisRank=0,basisScalarRows=0,marginalBlocks=0,marginalRefusals=0,marginalForms=0,scaledRows=0;
 let globalScale=1n;
 function alloc(d){if(!d.length)throw Error("empty domain");maxDomain=Math.max(maxDomain,d.length);domains.push(d);return domains.length-1;}
 function factor(vars,evalRow,kind){factors.push({vars:[...new Set(vars)].sort((a,b)=>a-b),evalRow,kind});}
 function sumLabel(counts){
  const entries=[...counts].sort((a,b)=>a[0]-b[0]);if(!entries.length)return null;
  let old=null,key="";
  for(const [v,w] of entries){
   key+=v+":"+w+";";
   if(cache.has(key)){old=cache.get(key);sharedSums++;continue;}
   if(old===null){old={v,weight:w};cache.set(key,old);continue;}
   const a=old,vals=[...new Set(domains[a.v].flatMap(x=>domains[v].map(y=>a.weight*x+w*y)))].sort((a,b)=>a-b);
   const h=alloc(vals);factor([a.v,v,h],x=>x(h)===a.weight*x(a.v)+w*x(v)?A.unit():A.zero(),"hint-sum");
   old={v:h,weight:1};cache.set(key,old);
  }return old;
 }
 function add(row,v,q){const z=A.add(row.get(v)||A.zero(),q);if(z.size)row.set(v,z);else row.delete(v);}
 if(blockPolicies!==null&&(blockPolicies.length!==p.blocks.length||blockPolicies.some(x=>!["boolean","hint","projected","basis","marginal","single","reduced"].includes(x))))throw Error("block policies");
 for(let bi=0;bi<p.blocks.length;bi++){
  const b=p.blocks[bi],mode=blockPolicies?.[bi]??(policy==="hybrid"?(new Set(b.slots.map(t=>t.v)).size>=threshold?"hint":"boolean"):policy),useHint=mode==="hint";
  if(useHint)hintBlocks++;else if(mode==="projected")projectedBlocks++;else if(mode==="basis")basisBlocks++;else if(mode==="marginal"||mode==="single"||mode==="reduced")marginalBlocks++;else booleanBlocks++;
  const hints=new Map();
  function hint(U){
   if(hints.has(U))return hints.get(U);
   if(++hintRequests>maxHintRequests)throw Error("hint request cap");
   const counts=new Map();for(const z of b.slots)if(!(z.S&U))counts.set(z.v,(counts.get(z.v)||0)+1);
   const h=sumLabel(counts);hints.set(U,h);return h;
  }
  const pending=[];
  for(const t of b.slots){
   if(byId.has(t.id))throw Error("duplicate incidence");
   const row=new Map();
   if(useHint)for(let U=t.S;;U=(U-1n)&t.S){
    if(pc(U)<=p.r){const h=hint(U);if(h)add(row,h.v,A.project(zero,BigInt(h.weight)*(pc(U)%2?-1n:1n)));}
    if(!U)break;
   }
   for(const z of b.slots){
    const m=pc(t.S&~z.S),h=m===0?1n:m<=p.r?0n:(p.r%2?-1n:1n)*choose(m-1,p.r);
    if(!h)continue;
    if(!useHint)add(row,z.v,A.project(zero,h));
    if(m>p.r){const e=p.vars[z.v].map((c,a)=>Number(c!==t.y[a]));if(p.vars[z.v].some((c,a)=>c!==t.y[a]&&c!==p.vars[t.v][a]))throw Error("two-local");add(row,z.v,A.project(e,-h));}
   }
   if(mode==="projected"){
    // Group identical projected polynomial coefficients, after exact cancellation.
    // Each group is represented by one deterministic scalar sum of its Boolean inputs.
    const groups=new Map();
    for(const [v,q] of row){
     const key=[...q].sort((a,b)=>a[0].localeCompare(b[0])).map(([k,c])=>k+":"+c).join(";");
     if(!groups.has(key))groups.set(key,{q,counts:new Map()});groups.get(key).counts.set(v,1);
    }
    row.clear();
    for(const {q,counts} of groups.values()){
     const h=sumLabel(counts);if(counts.size>1)projectedGroups++;
     add(row,h.v,new Map([...q].map(([k,c])=>[k,c*BigInt(h.weight)])));
    }
   }
   pending.push({t,row,scale:1n});
  }
  if(mode==="basis"){
   const f=projectedBasis(pending.map(x=>x.row),basisLimits);
   if(f.status==="factored"){
    basisRank+=f.rank;basisScalarRows+=f.scalarRows;
    const labels=f.basis.map(sumLabel);
    for(let i=0;i<pending.length;i++){
     const row=new Map();
     for(const [j,q] of f.rows[i]){const h=labels[j];if(!h)throw Error("empty basis form");add(row,h.v,new Map([...q].map(([k,c])=>[k,c*BigInt(h.weight)])));}
     pending[i].row=row;
    }
   }else basisRefusals++; // exact Boolean row fallback, no factorization claim
  }
  if(mode==="marginal"||mode==="single"||mode==="reduced"){
   const f=axis===order[0]&&caps[axis]===0?sideMeasurements(p,b,axis,{...basisLimits,single:mode==="single",reduced:mode==="reduced"}):{status:"excluded",reason:"not first zero-cutoff axis"};
   if(f.status==="factored"){
    // Check against the actual projected rows before constructing any labels.
    for(const item of pending){
     const D=f.scales.get(item.t.id),got=new Map();
     for(const [j,a] of f.rows.get(item.t.id))for(const [v,w] of f.forms[j])add(got,v,A.project(zero,a*BigInt(w)));
     const want=new Map([...item.row].map(([v,q])=>[v,new Map([...q].map(([k,c])=>[k,c*D]))]));
     if(got.size!==want.size||[...want].some(([v,q])=>got.get(v)?.size!==q.size||[...q].some(([k,c])=>got.get(v)?.get(k)!==c)))throw Error("projected marginal certificate");
    }
    marginalForms+=f.forms.length;
    const labels=f.forms.map(sumLabel);
    for(const item of pending){
     const row=new Map();
     for(const [j,a] of f.rows.get(item.t.id)){const h=labels[j];if(!h)throw Error("empty marginal");add(row,h.v,A.project(zero,a*BigInt(h.weight)));}
     item.row=row;item.scale=f.scales.get(item.t.id);if(item.scale!==1n)scaledRows++;
    }
   }else marginalRefusals++;
  }
  for(const {t,row,scale} of pending){
   const local=new Map(),remote=new Map();
   for(const [v,q] of row){const l=A.zero(),r=A.zero();for(const [k,c] of q){const d=Number(k.split(",").at(-1));if(d===0)l.set(k,c);else if(d===1)r.set(k,c);else throw Error("degree");}if(l.size)local.set(v,l);if(r.size)remote.set(v,r);}
   byId.set(t.id,{target:t.v,local,remote,scale});
  }
 }
 function linear(row,x){let z=A.zero();for(const [v,q] of row){const a=BigInt(x(v));if(a)z=A.add(z,new Map([...q].map(([k,c])=>[k,c*a])));}return z;}
 let id=0;
 for(const c of clauses){
  const clauseScale=c.reduce((z,_,j)=>z*byId.get(id+j).scale,1n);globalScale*=clauseScale;
  const b=alloc([0,1]);factor([b],x=>x(b)?neg(A.unit()):A.project(zero,clauseScale),"clause-switch");
  for(const lit of c){
   const t=byId.get(id++);if(!t||t.target!==Math.abs(lit)-1)throw Error("incidence identity");
   const j=t.remote.size?alloc([0,1]):null;
   factor([b,...(j===null?[]:[j]),...t.local.keys()],x=>{
    const selected=j!==null&&x(j);if(!x(b))return selected?A.zero():A.unit();if(selected)return A.unit();
    const z=linear(t.local,x);return lit>0?A.add(A.project(zero,t.scale),neg(z)):z;
   },"local-literal");
   if(j!==null)factor([j,...t.remote.keys()],x=>{if(!x(j))return A.unit();const z=linear(t.remote,x);return lit>0?neg(z):z;},"remote-literal");
  }
 }
 if(id!==byId.size)throw Error("incidence count");
 const used=new Set(factors.flatMap(f=>f.vars));for(let v=0;v<domains.length;v++)if(!used.has(v))factor([v],()=>A.unit(),"free");
 return {A,domains,factors,globalScale,stats:{hintBlocks,booleanBlocks,projectedBlocks,projectedGroups,basisBlocks,basisRefusals,basisRank,basisScalarRows,marginalBlocks,marginalRefusals,marginalForms,scaledRows,hintRequests,sharedSums,maxDomain,auxiliaries:domains.length-p.n}};
}
const cardinality=(vs,ds)=>vs.reduce((z,v)=>z*BigInt(ds[v].length),1n);
function plan(net,order=null){
 const {factors,domains}=net;
 let scopes=factors.map(f=>f.vars),initial=1n,peak=1n,work=0n,seq=[];
 for(const s of scopes){const z=cardinality(s,domains);if(z>initial)initial=z;work+=z;}
 const remaining=new Set(scopes.flat());
 while(remaining.size){
  let best=null;
  // Build incident-scope unions once per elimination, not once per candidate.
  const unions=new Map([...remaining].map(v=>[v,new Set()]));
  for(const s of scopes)for(const v of s)for(const w of s)unions.get(v).add(w);
  if(order){const v=order[seq.length];if(!remaining.has(v))throw Error("plan order");best={v,scope:[...unions.get(v)],q:cardinality([...unions.get(v)],domains)};}
  else for(const [v,s] of unions){const q=cardinality([...s],domains);if(!best||q<best.q||(q===best.q&&v<best.v))best={v,scope:[...s],q};}
  const count=scopes.filter(s=>s.includes(best.v)).length;
  if(best.q>peak)peak=best.q;
  // <= count-1 compatible joins plus one projection, each over at most q rows.
  work+=BigInt(count)*best.q;
  scopes=scopes.filter(s=>!s.includes(best.v));scopes.push(best.scope.filter(v=>v!==best.v));
  remaining.delete(best.v);seq.push(best.v);
 }
 if(order&&order.length!==seq.length)throw Error("plan length");
 return {order:seq,initial,peak,work};
}
function execute(net,certificate,{maxCandidates=65536,maxWork=2000000,maxTerms=2000000}={}){
 for(const cap of [maxCandidates,maxWork,maxTerms])if(!Number.isSafeInteger(cap)||cap<1)throw Error("invalid cap");
 const replay=plan(net,certificate.order);
 if(replay.peak!==certificate.peak||replay.initial!==certificate.initial||replay.work!==certificate.work)throw Error("certificate mismatch");
 const {A,domains,factors}=net,stats={initialEvaluations:0,matchedPairs:0,peakRows:0,peakTerms:0,eliminated:0};
 const fail=reason=>({status:"excluded",reason,stats});
 if(certificate.peak>BigInt(maxCandidates)||certificate.initial>BigInt(maxCandidates)||certificate.work>BigInt(maxWork))return fail("plan candidate cap");
 let fs=[];
 function check(f){let z=0;for(const p of f.rows.values())z+=p.size;stats.peakRows=Math.max(stats.peakRows,f.rows.size);stats.peakTerms=Math.max(stats.peakTerms,z);return z<=maxTerms;}
 for(const d of factors){
  const rows=new Map(),index=new Map(d.vars.map((v,i)=>[v,i])),q=Number(cardinality(d.vars,domains));
  for(let m=0;m<q;m++){
   let z=m;const digits=d.vars.map(v=>{const j=z%domains[v].length;z=Math.floor(z/domains[v].length);return j;});
   const p=d.evalRow(v=>{if(!index.has(v))throw Error("scope omission");return domains[v][digits[index.get(v)]];});stats.initialEvaluations++;if(p.size)rows.set(digits.join(","),p);
  }
  const f={vars:d.vars,rows};if(!check(f))return fail("initial term cap");fs.push(f);
 }
 const digits=k=>k===""?[]:k.split(",").map(Number);
 function join(a,b){
  const vars=[...new Set([...a.vars,...b.vars])].sort((x,y)=>x-y),ai=a.vars.map(v=>vars.indexOf(v)),bi=b.vars.map(v=>vars.indexOf(v)),common=a.vars.map((v,i)=>[i,b.vars.indexOf(v)]).filter(x=>x[1]>=0),index=new Map();
  if(cardinality(vars,domains)>BigInt(maxCandidates))return null;
  for(const [k,p] of b.rows){const d=digits(k),key=common.map(([,i])=>d[i]).join(",");if(!index.has(key))index.set(key,[]);index.get(key).push([d,p]);}
  const rows=new Map();let terms=0;
  for(const [k,p] of a.rows){const d=digits(k),key=common.map(([i])=>d[i]).join(",");for(const [e,q] of index.get(key)||[]){
   if(++stats.matchedPairs>maxWork)return null;const z=A.mul(p,q);if(!z.size)continue;
   const v=Array(vars.length);ai.forEach((j,i)=>v[j]=d[i]);bi.forEach((j,i)=>v[j]=e[i]);rows.set(v.join(","),z);terms+=z.size;if(terms>maxTerms)return null;
  }}
  const f={vars,rows};check(f);return f;
 }
 for(const v of certificate.order){
  const inc=fs.filter(f=>f.vars.includes(v)).sort((a,b)=>a.rows.size-b.rows.size);fs=fs.filter(f=>!f.vars.includes(v));if(!inc.length)throw Error("missing variable");
  let f=inc[0];for(const q of inc.slice(1)){f=join(f,q);if(!f)return fail("join cap");}
  const i=f.vars.indexOf(v),rows=new Map();for(const [k,p] of f.rows){const d=digits(k);d.splice(i,1);const key=d.join(","),z=A.add(rows.get(key)||A.zero(),p);if(z.size)rows.set(key,z);else rows.delete(key);}
  const q={vars:f.vars.filter(x=>x!==v),rows};if(!check(q))return fail("projection cap");fs.push(q);stats.eliminated++;
 }
 let p=A.unit();for(const f of fs){if(f.vars.length)throw Error("incomplete plan");p=A.mul(p,f.rows.get("")||A.zero());}
 const D=net.globalScale??1n;
 if(D!==1n){for(const [k,c] of p){if(c%D)throw Error("inexact polynomial unscale");p.set(k,c/D);}}
 return {status:"computed",value:A.observe(p),polynomial:p,stats};
}
function choosePlan(p,clauses,axis,caps,order,{maxTrials=32,maxCandidates=65536,maxWork=2000000}={}){
 if([maxTrials,maxCandidates,maxWork].some(x=>!Number.isSafeInteger(x)||x<1))throw Error("trial cap");
 let best=null,trials=0,seen=new Set();
 function trial(modes){
  if(trials>=maxTrials||seen.has(modes.join(",")))return false;
  seen.add(modes.join(","));trials++;
  const net=build(p,clauses,axis,caps,order,{blockPolicies:modes}),cert=plan(net);
  const admitted=cert.work<=BigInt(maxWork)&&cert.peak<=BigInt(maxCandidates)&&cert.initial<=BigInt(maxCandidates);
  if(!best||(admitted&&!best.admitted)||(admitted===best.admitted&&(cert.work<best.cert.work||(cert.work===best.cert.work&&cert.peak<best.cert.peak)))){
   best={modes:[...modes],net,cert,admitted};return true;
  }return false;
 }
 for(const mode of ["boolean","projected","hint","basis","marginal","single","reduced"])trial(p.blocks.map(()=>mode));
 // One bounded coordinate-descent pass from the best homogeneous representation.
 for(let i=0;i<p.blocks.length&&trials<maxTrials;i++){
  if(new Set(p.blocks[i].slots.map(t=>t.v)).size<2)continue;
  for(const mode of ["boolean","projected","hint","basis","marginal","single","reduced"]){
   const modes=[...best.modes];modes[i]=mode;trial(modes);
  }
 }
 return {...best,trials};
}
function checkFixture(p,clauses){
 const caps=Array(p.u).fill(p.cutoff),order=Array.from({length:p.u},(_,i)=>p.u-1-i);
 let total=0n,brute=0n,checks=0,remote=0,nonbinary=0,mixed=0,selectedPolicies=0;
 for(let m=0;m<2**p.n;m++)if(clauses.every(c=>c.some(l=>Boolean((m>>(Math.abs(l)-1))&1)===(l>0))))brute++;
 for(const axis of order){
  const ref=reference(p,clauses,axis,caps,order,algebra);
  const candidates=["boolean","hint","projected","hybrid","basis","marginal","single","reduced"].map(policy=>{const net=build(p,clauses,axis,caps,order,{policy});return {net,cert:plan(net)};});
  const best=choosePlan(p,clauses,axis,caps,order,{maxTrials:8});
  candidates.push(best);
  for(const {net,cert} of candidates){
   const out=execute(net,cert);
   if(out.status!=="computed"||out.polynomial.size!==ref.size||[...ref].some(([k,v])=>out.polynomial.get(k)!==v))throw Error("coefficient identity "+axis+" "+out.reason);
   if(net.stats.maxDomain>2)nonbinary++;
   if(net.stats.hintBlocks&&net.stats.booleanBlocks)mixed++;
   if(net.factors.some(f=>f.kind==="remote-literal"))remote++;
   checks++;
  }
  if(best.modes.some(x=>x!=="boolean"))selectedPolicies++;
  if([candidates[0],candidates[1],candidates[2],candidates[4],candidates[5],candidates[6],candidates[7]].some(x=>x.cert.work<best.cert.work))throw Error("selection regression");
  total+=algebra(caps,axis,order).observe(ref);
 }
 if(total!==brute)throw Error("count identity");
 return {checks,remote,nonbinary,mixed,selectedPolicies};
}
function test(start=1,end=12){
 let result={formulas:0,checks:0,remote:0,nonbinary:0,mixed:0,selectedPolicies:0};
 for(let seed=start;seed<=end;seed++){
  let p,clauses;
  if(seed<=2){
   ({p,clauses}=remoteFixture(seed));
   const t={...p.blocks[0].slots[0],id:p.M};
   p={...p,M:p.M+1,blocks:[...p.blocks,{left:p.blocks[0].left,right:p.blocks[0].right,slots:[t]}]};
   clauses=[...clauses,[seed%2?1:-1]];
  }else{
   let st=seed;const rnd=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;};
   const n=3+rnd(4),g=2+rnd(3),k=1+rnd(2),r=rnd(k),pool=Array.from({length:n},(_,i)=>i+1).flatMap(v=>[v,v,v]);clauses=[];
   while(pool.length&&clauses.length<5){const c=[];for(let j=0,jj=1+rnd(3);j<jj&&pool.length;j++){const v=pool.splice(rnd(pool.length),1)[0];c.push(rnd(2)?v:-v);}clauses.push(c);}if(seed%7===0)clauses.push([]);
   p=layout(n,clauses,g,k,r,["type","plurality","spread"][seed%3]);
  }
  const q=checkFixture(p,clauses);for(const [k,v] of Object.entries(q))result[k]+=v;result.formulas++;
 }
 return result;
}

function* slots(u,k,start=0,mask=0n){
 if(!k){yield mask;return;}
 for(let i=start;i<=u-k;i++)yield* slots(u,k-1,i+1,mask|(1n<<BigInt(i)));
}
function denseBlock(k=4){
 if(!Number.isSafeInteger(k)||k<1||k>5)throw Error("dense fixture size");
 const u=2*k,ss=[...slots(u,k)],n=ss.length;
 const vars=ss.map(S=>Array.from({length:u},(_,a)=>Number((S>>BigInt(a))&1n)));
 const b={left:Array(u).fill(0),right:Array(u).fill(1),slots:ss.map((S,v)=>({v,S,y:vars[v].map(x=>1-x),id:v}))};
 const p={n,u,g:2,k,r:0,M:n,vars,blocks:[b]};
 const clauses=ss.map((_,v)=>[v+1]),order=Array.from({length:u},(_,a)=>a);
 // This is ONLY axis zero's owned observation, not the full CNF count.
 const caps=Array(u).fill(n*u);caps[0]=0;
 const m=n/2,expected=Array.from({length:m+1},(_,j)=>choose(m,j)*BigInt(j)**BigInt(m)).reduce((a,b)=>a+b,0n)**2n;
 const plans={};
 for(const policy of ["boolean","hint","projected","basis"]){
  const net=build(p,clauses,0,caps,order,{policy}),cert=plan(net);
  plans[policy]={peak:cert.peak,work:cert.work,stats:net.stats};
  if(policy==="projected"||policy==="basis"){
   const out=execute(net,cert,{maxCandidates:65536,maxWork:50000000});
   if(out.status!=="computed"||out.value!==expected)throw Error("dense owned contribution "+out.reason);
   plans[policy].execution=out.stats;
  }
 }
 return {k,n,sideSize:m,expected,plans};
}
function weightedMultiHint(){
 const ss=[3n,5n,9n,6n,10n,12n],vs=[0,0,1,1,2,2],z=[0,0,0,0];
 const p={n:3,u:4,g:2,k:2,r:1,vars:[z,z,z],blocks:[{left:z,right:z,slots:ss.map((S,id)=>({v:vs[id],S,y:z,id}))}],cutoff:0,M:6};
 return checkFixture(p,[[1],[-1],[2],[2],[-3],[3]]);
}


function rankBench(){
 const results=[];
 for(const [k,r] of [[3,1],[4,1],[4,2]]){
  const u=2*k,ss=[...slots(u,k)],n=ss.length,vars=ss.map(S=>Array.from({length:u},(_,a)=>Number((S>>BigInt(a))&1n)));
  const p={n,u,g:2,k,r,M:n,vars,blocks:[{left:Array(u).fill(0),right:Array(u).fill(1),slots:ss.map((S,v)=>({v,S,y:vars[v].map(x=>1-x),id:v}))}]};
  const cs=ss.map((_,i)=>[i+1]),order=Array.from({length:u},(_,i)=>i),caps=Array(u).fill(n*u);caps[0]=0;
  const row={k,r,n};
  for(const policy of ["boolean","projected","basis"]){
   const net=build(p,cs,0,caps,order,{policy}),q=plan(net);
   row[policy]={peak:q.peak,work:q.work,rank:net.stats.basisRank,refusals:net.stats.basisRefusals,maxDomain:net.stats.maxDomain};
  }
  results.push(row);
 }
 return results;
}
function basisRefusalTest(){
 const {p,clauses}=remoteFixture(1),caps=Array(4).fill(p.cutoff),order=[3,2,1,0],axis=3;
 const net=build(p,clauses,axis,caps,order,{policy:"basis",basisLimits:{maxCells:1,maxBits:128,maxWeight:4096}}),q=plan(net),out=execute(net,q),ref=reference(p,clauses,axis,caps,order,algebra);
 if(net.stats.basisRefusals!==2||out.status!=="computed"||out.polynomial.size!==ref.size||[...ref].some(([k,v])=>out.polynomial.get(k)!==v))throw Error("basis refusal semantics");
 return {refused:net.stats.basisRefusals,correct:true};
}


function marginalFixture(seed){
 const u=6,k=3,r=1,ss=[7n,11n,19n,14n,22n,26n],n=ss.length,vars=ss.map(S=>Array.from({length:u},(_,a)=>Number((S>>BigInt(a))&1n)));
 const blocks=Array.from({length:2},(_,j)=>({left:Array(u).fill(0),right:Array(u).fill(1),slots:ss.map((S,v)=>({v,S,y:vars[v].map(x=>1-x),id:2*v+j}))}));
 const clauses=ss.map((_,v)=>[(v+1)*(seed&(1<<v)?-1:1),(v+1)*(seed&(1<<((v+1)%n))?-1:1)]);
 return {p:{n,u,k,r,g:2,M:n*2,vars,blocks},clauses};
}
function marginalTest(){
 let checks=0,scaled=0,nonzeroScaled=0,fullCounts=0,plans=[];
 for(let seed=1;seed<=6;seed++){
  const {p,clauses}=marginalFixture(seed),order=Array.from({length:p.u},(_,a)=>a),caps=Array(p.u).fill(0);caps[1]=p.M*p.u;
  let sum=0n;
  for(const axis of (seed===1?order:[0])){
   const r=reference(p,clauses,axis,caps,order,algebra);
   for(const policy of ["marginal","single","reduced"]){
    const net=build(p,clauses,axis,caps,order,{policy}),q=plan(net),out=execute(net,q);
    if(out.status!=="computed"||out.polynomial.size!==r.size||[...r].some(([k,v])=>out.polynomial.get(k)!==v))throw Error("marginal coefficient mismatch");
    checks++;if(net.globalScale>1n)scaled++;if(net.globalScale>1n&&out.value!==0n)nonzeroScaled++;
    if(seed===1&&axis===0)plans.push({policy,scale:net.globalScale,peak:q.peak,work:q.work,forms:net.stats.marginalForms,value:out.value});
   }
   sum+=algebra(caps,axis,order).observe(r);
  }
  if(seed===1){let brute=0n;for(let m=0;m<2**p.n;m++)if(clauses.every(c=>c.some(l=>Boolean((m>>(Math.abs(l)-1))&1)===(l>0))))brute++;if(sum!==brute)throw Error("full count");fullCounts++;}
 }
 return {checks,scaled,nonzeroScaled,fullCounts,plans};
}
function marginalBench(){
 const results=[];
 for(const [k,r] of [[3,1],[4,0],[4,1],[4,2]]){
  const u=2*k,ss=[...slots(u,k)],n=ss.length,vars=ss.map(S=>Array.from({length:u},(_,a)=>Number((S>>BigInt(a))&1n)));
  const p={n,u,g:2,k,r,M:n,vars,blocks:[{left:Array(u).fill(0),right:Array(u).fill(1),slots:ss.map((S,v)=>({v,S,y:vars[v].map(x=>1-x),id:v}))}]};
  const cs=ss.map((_,i)=>[i+1]),order=Array.from({length:u},(_,i)=>i),caps=Array(u).fill(n*u);caps[0]=0;
  const row={k,r,n};
  for(const policy of ["boolean","projected","basis","marginal","reduced","single"]){
   const net=build(p,cs,0,caps,order,{policy}),q=plan(net);
   row[policy]={peak:q.peak,work:q.work,forms:net.stats.marginalForms,scaleBits:net.globalScale.toString(2).length,maxDomain:net.stats.maxDomain};
  }results.push(row);
 }
 return results;
}

export {build,plan,execute,choosePlan,test,checkFixture,denseBlock,weightedMultiHint,rankBench,basisRefusalTest,marginalTest,marginalBench};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2),result=args[0]==="--marginal-test"?marginalTest():args[0]==="--marginal-bench"?marginalBench():args[0]==="--rank"?rankBench():args[0]==="--refusal"?basisRefusalTest():args[0]==="--dense"?denseBlock(Number(args[1]||4)):args[0]==="--weighted"?weightedMultiHint():test(Number(args[0]||1),Number(args[1]||12));
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
