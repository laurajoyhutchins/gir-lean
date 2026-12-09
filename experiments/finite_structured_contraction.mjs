// Nonuniform ownership, quotient marker algebra and exact factor elimination.
// Independent experiment based on GIR's common marked reference polynomial.
// No Lean, operational complexity or end-to-end GIR qualification.
import {pathToFileURL} from "node:url";
function spec(caps,axis,order=caps.map((_,i)=>i)){
 if(!Array.isArray(caps)||!caps.length||caps.some(c=>!Number.isSafeInteger(c)||c<0)||order.length!==caps.length||new Set(order).size!==caps.length||order.some(a=>!Number.isSafeInteger(a)||a<0||a>=caps.length)||!order.includes(axis))throw Error("invalid ownership");
 const previous=order.slice(0,order.indexOf(axis));
 return {width:caps.length,axis,previous,thresholds:previous.map(a=>caps[a]+1),cutoff:caps[axis]};
}

function coversDegree(caps,degree){return BigInt(degree)<caps.reduce((s,x)=>s+BigInt(x)+1n,0n);}

function optimizeCaps(weights,degree,maxCaps){
 const u=weights.length;
 if(!Number.isSafeInteger(degree)||degree<0||!u||maxCaps.length!==u||weights.some((w,i)=>!Array.isArray(w)||w.length!==maxCaps[i]+1||w.some(x=>typeof x!=="bigint"||x<0n)))throw Error("invalid cap cost table");
 // Coverage by total degree: sum caps >= max(0,degree-u+1).
 const need=Math.max(0,degree-u+1);
 if(need>maxCaps.reduce((s,x)=>s+x,0))return null;
 let dp=new Map([[0,{cost:0n,caps:[]}]]);
 for(let a=0;a<u;a++){
  let next=new Map();
  for(const [d,x] of dp)for(let c=0;c<=maxCaps[a];c++){
   const j=Math.min(need,d+c),cost=x.cost+weights[a][c],old=next.get(j);
   if(!old||cost<old.cost)next.set(j,{cost,caps:[...x.caps,c]});
  }
  dp=next;
 }
 return dp.get(need)||null;
}

function algebra(caps,axis,order){
 const s=spec(caps,axis,order),zero=()=>new Map(),unit=()=>new Map([[Array(s.previous.length+1).fill(0).join(","),1n]]);
 function insert(p,e,c){if(!c)return;const k=e.join(","),x=(p.get(k)||0n)+c;if(x)p.set(k,x);else p.delete(k);}
 function project(e,c=1n){
  if(e.length!==s.width||e.some(x=>!Number.isSafeInteger(x)||x<0))throw Error("invalid exponent");
  const p=zero();if(e[s.axis]<=s.cutoff)insert(p,[...s.previous.map((a,i)=>Math.min(e[a],s.thresholds[i])),e[s.axis]],c);
  return p;
 }
 function add(p,q){const r=new Map(p);for(const [k,c] of q){const e=k.split(",").map(Number);insert(r,e,c);}return r;}
 function mul(p,q){
  const r=zero();
  for(const [x,c] of p)for(const [y,d] of q){
   const a=x.split(",").map(Number),b=y.split(",").map(Number),j=s.previous.length;
   if(a[j]+b[j]>s.cutoff)continue;
   insert(r,[...s.thresholds.map((t,i)=>Math.min(t,a[i]+b[i])),a[j]+b[j]],c*d);
  }
  return r;
 }
 function observe(p){let v=0n;for(const [k,c] of p){const e=k.split(",").map(Number);if(s.thresholds.every((t,i)=>e[i]===t))v+=c;}return v;}
 return {s,zero,unit,project,add,mul,observe};
}

function eliminate(factors,alg,{maxTableEntries=1048576}={}){
 if(!Number.isSafeInteger(maxTableEntries)||maxTableEntries<1)throw Error("bad table cap");
 let fs=factors.map(f=>({vars:[...f.vars],rows:new Map(f.rows)}));
 for(const f of fs)if(new Set(f.vars).size!==f.vars.length||f.vars.some(v=>!Number.isSafeInteger(v)||v<0)||[...f.rows.keys()].some(k=>k.length!==f.vars.length||/[^01]/.test(k)))throw Error("invalid factor");
 let stats={joins:0,eliminated:0,peakRows:Math.max(1,...fs.map(f=>f.rows.size)),peakScope:Math.max(0,...fs.map(f=>f.vars.length)),pairTests:0n};
 if(stats.peakRows>maxTableEntries)return {status:"excluded",reason:"input table cap",stats};
 function merge(a,b){
  const vars=[...new Set([...a.vars,...b.vars])].sort((x,y)=>x-y),ai=a.vars.map(x=>vars.indexOf(x)),bi=b.vars.map(x=>vars.indexOf(x));
  const shared=a.vars.map((x,i)=>[i,b.vars.indexOf(x)]).filter(x=>x[1]>=0);
  const rows=new Map();
  for(const [ak,p] of a.rows)for(const [bk,q] of b.rows){
   stats.pairTests++;
   if(!shared.every(([i,j])=>ak[i]===bk[j]))continue;
   const v=Array(vars.length);ai.forEach((j,i)=>v[j]=ak[i]);bi.forEach((j,i)=>v[j]=bk[i]);
   const z=alg.mul(p,q);if(!z.size)continue;
   rows.set(v.join(""),z);if(rows.size>maxTableEntries)return null;
  }
  stats.joins++;stats.peakRows=Math.max(stats.peakRows,rows.size);stats.peakScope=Math.max(stats.peakScope,vars.length);
  return {vars,rows};
 }
 for(;;){
  const vars=[...new Set(fs.flatMap(f=>f.vars))];
  if(!vars.length)break;
  // Greedy minimum union-scope elimination, deterministic tie break.
  let v=vars.reduce((a,b)=>{
   const width=x=>new Set(fs.filter(f=>f.vars.includes(x)).flatMap(f=>f.vars)).size;
   return width(b)<width(a)||(width(b)===width(a)&&b<a)?b:a;
  });
  const incident=fs.filter(f=>f.vars.includes(v)).sort((a,b)=>a.rows.size-b.rows.size);
  fs=fs.filter(f=>!f.vars.includes(v));
  let f=incident[0];for(const q of incident.slice(1)){f=merge(f,q);if(!f)return {status:"excluded",reason:"join table cap",stats};}
  const idx=f.vars.indexOf(v),rows=new Map();
  for(const [k,p] of f.rows){const key=k.slice(0,idx)+k.slice(idx+1),z=alg.add(rows.get(key)||alg.zero(),p);if(z.size)rows.set(key,z);else rows.delete(key);}
  fs.push({vars:f.vars.filter(x=>x!==v),rows});stats.eliminated++;
 }
 let p=alg.unit();for(const f of fs)p=alg.mul(p,f.rows.get("")||alg.zero());
 return {status:"computed",polynomial:p,value:alg.observe(p),stats};
}

function selfTest(){
 const assert=(x,m)=>{if(!x)throw Error(m);};
 let cases=0,elimCases=0,capCases=0;
 for(let seed=1;seed<=150;seed++){
  let state=seed;function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;}
  const u=2+rnd(4),factors=Array.from({length:1+rnd(5)},()=>Array.from({length:1+rnd(5)},()=>({e:Array.from({length:u},()=>rnd(3)),c:BigInt(rnd(7)-3)})));
  let degree=factors.reduce((s,f)=>s+Math.max(...f.map(t=>t.e.reduce((a,b)=>a+b,0))),0);
  let caps=Array(u).fill(0);for(let i=0;i<Math.max(0,degree-u+1);i++)caps[rnd(u)]++;
  const order=Array.from({length:u},(_,i)=>u-1-i);
  let full=new Map([[Array(u).fill(0).join(","),1n]]);
  for(const f of factors){let z=new Map();for(const [key,c] of full)for(const t of f){let k=key.split(",").map((x,i)=>Number(x)+t.e[i]).join(",");z.set(k,(z.get(k)||0n)+c*t.c);}full=z;}
  let sum=0n;
  for(const a of order){
   let A=algebra(caps,a,order),p=A.unit();for(const f of factors)p=A.mul(p,f.reduce((s,t)=>A.add(s,A.project(t.e,t.c)),A.zero()));
   let ref=0n;for(const [k,c] of full){let e=k.split(",").map(Number);if(order.find(i=>e[i]<=caps[i])===a)ref+=c;}
   assert(A.observe(p)===ref,"quotient observation");sum+=ref;cases++;
  }
  assert(coversDegree(caps,degree)&&sum===[...full.values()].reduce((s,x)=>s+x,0n),"ownership");
  let a=rnd(u),A=algebra(caps,a,order),n=2+rnd(5),fs=[];
  for(let i=0;i<1+rnd(5);i++){
   const vs=Array.from({length:n},(_,j)=>j).filter(()=>rnd(2));let rows=new Map();
   for(let mask=0;mask<2**vs.length;mask++){
    let key=vs.map((_,j)=>String((mask>>j)&1)).join("");
    const p=A.add(A.project(Array.from({length:u},()=>rnd(3)),BigInt(rnd(5)-2)),A.project(Array.from({length:u},()=>rnd(3)),BigInt(rnd(5)-2)));
    if(p.size)rows.set(key,p);
   }fs.push({vars:vs,rows});
  }
  let used=[...new Set(fs.flatMap(f=>f.vars))],ref=A.zero();
  for(let mask=0;mask<2**used.length;mask++){
   let p=A.unit();for(const f of fs){let key=f.vars.map(v=>String((mask>>used.indexOf(v))&1)).join("");p=A.mul(p,f.rows.get(key)||A.zero());}
   ref=A.add(ref,p);
  }
  const out=eliminate(fs,A);assert(out.status==="computed"&&out.value===A.observe(ref)&&out.polynomial.size===ref.size&&[...ref].every(([k,v])=>out.polynomial.get(k)===v),"factor elimination");elimCases++;
  let w=Array.from({length:u},()=>Array.from({length:4},()=>BigInt(rnd(20)))),max=Array(u).fill(3),d=rnd(4*u+1),o=optimizeCaps(w,d,max),best=null;
  for(let mask=0;mask<4**u;mask++){let cs=Array.from({length:u},(_,i)=>(mask>>(2*i))&3);if(coversDegree(cs,d)){let c=cs.reduce((s,x,i)=>s+w[i][x],0n);if(best===null||c<best)best=c;}}
  assert((o?.cost??null)===best,"cap optimum");capCases++;
 }
 return {ownedObservations:cases,eliminationCases:elimCases,capOptimizationCases:capCases};
}
export {spec,coversDegree,optimizeCaps,algebra,eliminate,selfTest};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)console.log(selfTest());
