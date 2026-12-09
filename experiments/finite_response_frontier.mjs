// Exact weighted future-response frontier for the first-owner zero-cutoff scalar quotient.
// Each state retains partial values of live linear response forms, not independent hints.
// Experimental, signed integer weights, explicit refusal caps; not a uniform time theorem.
import {algebra} from "./finite_structured_contraction.mjs";
import {layout} from "./finite_interface_width.mjs";
import {reference,remoteFixture} from "./finite_hierarchical_contraction.mjs";
import {integerRowBasis} from "./finite_projected_lattice.mjs";
import {pathToFileURL} from "node:url";
function pc(x){let z=0;while(x){x&=x-1n;z++;}return z;}

function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}

function projectedRows(p,clauses,axis){
 // First owner, cutoff zero only. Independent coefficient check against prefix.
 const bit=1n<<BigInt(axis),rows=new Map();
 for(const b of p.blocks)for(const t of b.slots){
  if(rows.has(t.id))throw Error("duplicate incidence");
  const row=new Map();
  for(const z of b.slots){
   let h=0n;
   for(let U=t.S;;U=(U-1n)&t.S){if(pc(U)<=p.r&&!(U&z.S))h+=pc(U)%2?-1n:1n;if(!U)break;}
   const d=t.S===z.S?1n:0n,local=p.vars[z.v][axis]===t.y[axis],c=local?d:h;
   if(c)row.set(z.v,(row.get(z.v)||0n)+c);
  }
  for(const [v,c] of row)if(!c)row.delete(v);
  rows.set(t.id,{target:t.v,row});
 }
 let id=0;const factors=clauses.map(c=>c.map(l=>{const t=rows.get(id++);if(!t||t.target!==Math.abs(l)-1)throw Error("incidence identity");return {positive:l>0,row:t.row};}));
 if(id!==rows.size)throw Error("incidence count");
 return factors;
}

function canonicalProblem(n,clauses){
 if(!Number.isSafeInteger(n)||n<0)throw Error("n");
 const forms=[],keys=new Map(),factors=[];
 for(const clause of clauses){
  const factor=[];
  for(const l of clause){
   const entries=[...l.row].filter(([,w])=>w!==0n).sort((a,b)=>a[0]-b[0]);
   if(entries.some(([v,w])=>!Number.isSafeInteger(v)||v<0||v>=n||typeof w!=="bigint"))throw Error("row");
   const key=entries.map(([v,w])=>v+":"+w).join(",");
   if(!keys.has(key)){keys.set(key,forms.length);forms.push(new Map(entries));}
   factor.push({form:keys.get(key),positive:!!l.positive});
  }factors.push(factor);
 }
 return {n,forms,factors};
}

function components(problem){
 const {n,forms,factors}=problem,parents=Array.from({length:n},(_,i)=>i);
 function root(v){while(parents[v]!==v){parents[v]=parents[parents[v]];v=parents[v];}return v;}
 for(const f of factors){
  const vs=[...new Set(f.flatMap(l=>[...forms[l.form].keys()]))];
  for(const v of vs.slice(1))parents[root(v)]=root(vs[0]);
 }
 const groups=new Map();
 for(let v=0;v<n;v++){const k=root(v);if(!groups.has(k))groups.set(k,{vars:[],factors:[]});groups.get(k).vars.push(v);}
 let constant=1n;
 for(const f of factors){
  const vs=f.flatMap(l=>[...forms[l.form].keys()]);
  if(vs.length)groups.get(root(vs[0])).factors.push(f);
  else constant*=1n-f.reduce((z,l)=>z*(l.positive?1n:0n),1n);
 }
 return {groups:[...groups.values()],constant};
}

function chooseOrder(vars,factors,forms){
 // Greedy: finish clauses and forms early, then minimize live coefficient rows.
 const scopes=factors.map(f=>new Set(f.flatMap(l=>[...forms[l.form].keys()]))),remaining=new Set(vars),seen=new Set(),order=[];
 while(remaining.size){
  let best=null;
  for(const v of remaining){
   const active=new Set();let closing=0;
   for(let i=0;i<factors.length;i++){
    const s=scopes[i];if(![...s].some(x=>remaining.has(x)&&x!==v)){if(s.has(v))closing++;continue;}
    if([...s].some(x=>seen.has(x)||x===v))for(const l of factors[i])if([...forms[l.form].keys()].some(x=>seen.has(x)||x===v))active.add(l.form);
   }
   const score=[active.size,-closing,v];
   if(!best||score[0]<best[0]||score[0]===best[0]&&(score[1]<best[1]||score[1]===best[1]&&score[2]<best[2]))best=score;
  }
  remaining.delete(best[2]);seen.add(best[2]);order.push(best[2]);
 }
 return order;
}

function runComponent(problem,group,{maxStates=100000,maxTransitions=2000000,maxKeyCells=2000000,ordering="greedy",batch=true,compress=true,basisLimits={maxCells:200000,maxBits:128}}={}){
 const {forms}=problem,{vars,factors}=group,stats={peakStates:1,peakLive:0,peakEncoded:0,peakKeyCells:0,basisStages:0,basisRefusals:0,transitions:0,batches:0,variables:vars.length,closedFactors:0};
 const fail=reason=>({status:"excluded",reason,stats});
 if(!factors.length)return {status:"computed",value:1n<<BigInt(vars.length),stats};
 const used=[...new Set(factors.flatMap(f=>f.map(l=>l.form)))].sort((a,b)=>a-b);
 const order=ordering==="greedy"?chooseOrder(vars,factors,forms):[...vars];
 const grouped=new Map();
 // Equal full response columns are indistinguishable to every factor.
 for(const v of order){const col=used.map(j=>forms[j].get(v)||0n),key=col.join(",");const k=batch?key:key+";"+v;if(!grouped.has(k))grouped.set(k,{col,vars:[]});grouped.get(k).vars.push(v);}
 const groups=[...grouped.values()],last=new Map(),first=new Map();
 for(let i=0;i<groups.length;i++)for(let j=0;j<used.length;j++)if(groups[i].col[j]){last.set(used[j],i);if(!first.has(used[j]))first.set(used[j],i);}
 const close=Array.from({length:groups.length},()=>[]),lastConsumer=new Map();
 for(const f of factors){const t=Math.max(...f.map(l=>last.get(l.form)??-1));if(t<0)throw Error("constant factor not removed");close[t].push(f);for(const l of f)lastConsumer.set(l.form,Math.max(lastConsumer.get(l.form)??-1,t));}
 let old=[],oldCodec=null,dp=new Map([["",1n]]);
 const dot=(row,x)=>row.reduce((z,c,j)=>z+c*x[j],0n);
 for(let i=0;i<groups.length;i++){
  const g=groups[i],m=g.vars.length,active=used.filter(j=>(first.get(j)??Infinity)<=i&&(lastConsumer.get(j)??-1)>=i),next=active.filter(j=>lastConsumer.get(j)>i),oldIndex=new Map(old.map((j,k)=>[j,k])),idx=new Map(active.map((j,k)=>[j,k])),cols=new Map(used.map((j,k)=>[j,g.col[k]]));
  stats.batches++;stats.peakLive=Math.max(stats.peakLive,active.length);
  const chooseWeights=Array.from({length:m+1},(_,h)=>choose(m,h)),out=new Map();
  let codec=null;
  if(compress&&next.length){
   const matrix=next.map(j=>groups.slice(0,i+1).map(g=>g.col[used.indexOf(j)]));
   const f=integerRowBasis(matrix,{...basisLimits,track:true});
   if(f.status==="factored"&&f.rank<next.length){codec=f;stats.basisStages++;}
   else if(f.status!=="factored")stats.basisRefusals++;
  }
  const width=codec?codec.rank:next.length;
  stats.peakEncoded=Math.max(stats.peakEncoded,width);
  for(const [key,w] of dp){
   const encoded=key===""?[]:key.split(",").map(BigInt),prev=oldCodec?oldCodec.coordinates.map(r=>dot(r,encoded)):encoded;
   for(let h=0;h<=m;h++){
    if(++stats.transitions>maxTransitions)return fail("transition cap");
    const z=active.map(j=>(oldIndex.has(j)?prev[oldIndex.get(j)]:0n)+BigInt(h)*cols.get(j));
    let weight=w*chooseWeights[h];
    for(const f of close[i]){let product=1n;for(const l of f){const x=idx.has(l.form)?z[idx.get(l.form)]:0n;product*=l.positive?1n-x:x;}weight*=1n-product;if(!weight)break;}
    if(weight){const live=next.map(j=>z[idx.get(j)]),k=(codec?codec.transform.map(r=>dot(r,live)):live).join(","),v=(out.get(k)||0n)+weight;if(v)out.set(k,v);else out.delete(k);}
    stats.peakStates=Math.max(stats.peakStates,out.size);stats.peakKeyCells=Math.max(stats.peakKeyCells,out.size*Math.max(1,width));
    if(out.size>maxStates||out.size*Math.max(1,width)>maxKeyCells)return fail("state/key cap");
   }
  }
  stats.closedFactors+=close[i].length;stats.peakStates=Math.max(stats.peakStates,out.size);old=next;oldCodec=codec;dp=out;
 }
 if(old.length)throw Error("nonempty final frontier");
 return {status:"computed",value:dp.get("")||0n,stats};
}

function contract(n,clauses,options={}){
 for(const name of ["maxStates","maxTransitions","maxKeyCells"])if(options[name]!==undefined&&(!Number.isSafeInteger(options[name])||options[name]<1))throw Error("limits");
 const p=canonicalProblem(n,clauses),{groups,constant}=components(p);
 let value=constant,stats={components:groups.length,forms:p.forms.length,peakStates:1,peakLive:0,peakEncoded:0,peakKeyCells:0,basisStages:0,basisRefusals:0,transitions:0,batches:0,closedFactors:0};
 if(!constant)return {status:"computed",value:0n,stats};
 for(const group of groups){
  const r=runComponent(p,group,options);
  for(const k of ["peakStates","peakLive","peakEncoded","peakKeyCells"])stats[k]=Math.max(stats[k],r.stats[k]);
  for(const k of ["transitions","batches","closedFactors","basisStages","basisRefusals"])stats[k]+=r.stats[k];
  if(r.status!=="computed")return {status:"excluded",reason:r.reason,stats};
  value*=r.value;
 }
 return {status:"computed",value,stats};
}

function brute(n,clauses){
 let z=0n;
 for(let mask=0;mask<2**n;mask++){
  let w=1n;
  for(const f of clauses){let q=1n;for(const l of f){let v=0n;for(const [i,c] of l.row)if(Math.floor(mask/2**i)%2)v+=c;q*=l.positive?1n-v:v;}w*=1n-q;}
  z+=w;
 }return z;
}

function test(){
 let cases=0,checks=0,signed=0;
 for(let seed=1;seed<=120;seed++){
  let st=seed;const rnd=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;};
  const n=1+rnd(8),clauses=Array.from({length:rnd(6)},()=>Array.from({length:rnd(4)},()=>({positive:!!rnd(2),row:new Map(Array.from({length:n},(_,v)=>[v,BigInt(rnd(5)-2)]).filter(([,x])=>x))})));
  const expected=brute(n,clauses);if(expected<0n)signed++;
  for(const batch of [false,true])for(const ordering of ["greedy","input"])for(const compress of [false,true]){
   const out=contract(n,clauses,{batch,ordering,compress});if(out.status!=="computed"||out.value!==expected)throw Error("signed frontier "+seed);checks++;
  }cases++;
 }
 // Two equal columns must carry binomial multiplicities, including unused bits.
 const a=contract(4,[[{positive:true,row:new Map([[0,1n],[1,1n]])}]]);
 if(a.value!==16n)throw Error("multiplicity");
 const refusal=contract(2,[[{positive:true,row:new Map([[0,1n],[1,2n]])}]],{maxTransitions:1});
 if(refusal.status!=="excluded")throw Error("cap");
 return {cases,checks,signed};
}

function occupiedTest(){
 let checks=0,nonzeroRemoteFixture=0;
 for(let seed=1;seed<=60;seed++){
  let p,cs;
  if(seed<=20)({p,clauses:cs}=remoteFixture(seed));
  else{
   let st=seed;const rnd=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;};
   const n=3+rnd(5),g=2+rnd(3),k=1+rnd(2),r=rnd(k),pool=Array.from({length:n},(_,i)=>i+1).flatMap(v=>[v,v,v]);cs=[];
   while(pool.length&&cs.length<8){let c=[];for(let j=0,jj=1+rnd(3);j<jj&&pool.length;j++){let v=pool.splice(rnd(pool.length),1)[0];c.push(rnd(2)?v:-v);}cs.push(c);}
   p=layout(n,cs,g,k,r,["type","plurality","spread"][seed%3]);
  }
  for(let axis=0;axis<p.u;axis++){
   const order=[axis,...Array.from({length:p.u},(_,i)=>i).filter(a=>a!==axis)],caps=Array(p.u).fill(p.M*p.u);caps[axis]=0;
   const ref=algebra(caps,axis,order).observe(reference(p,cs,axis,caps,order,algebra)),rows=projectedRows(p,cs,axis);
   for(const compress of [false,true]){
    const out=contract(p.n,rows,{compress});
    if(out.status!=="computed"||out.value!==ref)throw Error("occupied mismatch "+seed+" "+axis);
    checks++;
   }
   if(seed<=20&&ref!==0n)nonzeroRemoteFixture++;
  }
 }return {checks,nonzeroRemoteFixture};
}
function* masks(u,k,start=0,x=0n){if(!k){yield x;return;}for(let i=start;i<=u-k;i++)yield* masks(u,k-1,i+1,x|(1n<<BigInt(i)));}
function benchmark(){
 const results=[];
 for(const [k,r] of [[3,0],[3,1],[4,0],[4,1],[4,2],[5,0]]){
  const u=2*k,ss=[...masks(u,k)],n=ss.length,vars=ss.map(S=>Array.from({length:u},(_,a)=>Number((S>>BigInt(a))&1n)));
  const p={n,u,g:2,k,r,M:n,vars,blocks:[{left:Array(u).fill(0),right:Array(u).fill(1),slots:ss.map((S,v)=>({v,S,y:vars[v].map(x=>1-x),id:v}))}]};
  const rows=projectedRows(p,ss.map((_,i)=>[i+1]),0),result={k,r,n};
  for(const compress of [false,true]){
   const out=contract(n,rows,{ordering:"input",maxStates:20000,maxKeyCells:300000,maxTransitions:200000,compress});
   let checked=false;
   if(out.status==="computed"&&r===0){const m=n/2;let z=0n;for(let j=0;j<=m;j++)z+=choose(m,j)*BigInt(j)**BigInt(m);if(out.value!==z*z)throw Error("dense response");checked=true;}
   if(out.status==="computed"&&n<=20){if(out.value!==brute(n,rows))throw Error("brute response");checked=true;}
   result[compress?"compressed":"plain"]={...out,checked};
  }
  results.push(result);
 }return results;
}

export {projectedRows,canonicalProblem,contract,brute,test,occupiedTest,benchmark};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const arg=process.argv[2],result=arg==="--occupied"?occupiedTest():arg==="--bench"?benchmark():test();
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
