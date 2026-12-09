// Graph-separator information lower bound and zero-marker reference scheme.
// Independent experimental counting contract; no Lean or operational qualification.
// The lower bound applies to the specified all-axis unpruned bucket traversal.
import {pathToFileURL} from "node:url";
import {regularFixture} from "./practical_resource_gate.mjs";
function primalGraph(n,clauses){
 if(!Number.isSafeInteger(n)||n<0||!Array.isArray(clauses))throw Error("invalid formula");
 const adj=Array.from({length:n},()=>new Set());
 for(const c of clauses){
  if(!Array.isArray(c)||c.some(x=>!Number.isSafeInteger(x)||x===0||Math.abs(x)>n))throw Error("invalid literal");
  const v=[...new Set(c.map(x=>Math.abs(x)-1))];for(const i of v)for(const j of v)if(i!==j)adj[i].add(j);
 }
 return adj;
}

function witnessPacking(adj,cap,trials=64){
 if(!Number.isSafeInteger(cap)||cap<1||!Number.isSafeInteger(trials)||trials<1)throw Error("invalid packing parameters");
 let best=[];
 for(let trial=0;trial<trials;trial++){
  const n=adj.length;let state=(trial+1)>>>0;function rand(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
  const perm=Array.from({length:n},(_,i)=>i);for(let j=n-1;j>0;j--){let i=rand()%(j+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
  const order=Array(n);perm.forEach((v,i)=>order[v]=i);
  const available=new Set(perm),groups=[];
  while(available.size){
    const start=available.values().next().value,group=[start],seen=new Set(group);
    for(let head=0;head<group.length&&group.length<=cap;head++){
      const ns=[...adj[group[head]]].filter(v=>available.has(v)&&!seen.has(v)).sort((a,b)=>order[a]-order[b]);
      for(const v of ns){seen.add(v);group.push(v);if(group.length===cap+1)break;}
    }
    for(const v of group)available.delete(v);
    if(group.length===cap+1)groups.push(group);
  }
  if(groups.length>best.length)best=groups;
 }
 return best;
}

function verifyPacking(adj,cap,groups){
 if(!Number.isSafeInteger(cap)||cap<1||!Array.isArray(groups))return false;
 const used=new Set();
 for(const group of groups){
  if(!Array.isArray(group)||group.length!==cap+1)return false;
  const local=new Set(group);if(local.size!==group.length)return false;
  for(const v of group){if(!Number.isSafeInteger(v)||v<0||v>=adj.length||used.has(v))return false;used.add(v);}
  const reached=new Set([group[0]]),q=[group[0]];
  for(let i=0;i<q.length;i++)for(const v of adj[q[i]])if(local.has(v)&&!reached.has(v)){reached.add(v);q.push(v);}
  if(reached.size!==group.length)return false;
 }
 return true;
}

function choose(n,k){if(k<0||k>n)return 0n;k=Math.min(k,n-k);let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-j+1)/BigInt(j);return x;}

function balancedSum(n,g){let f=Math.floor(n/g),r=n%g;return BigInt(g-r)*(1n<<BigInt(f))+BigInt(r)*(1n<<BigInt(f+1));}

function log2(x){let s=Math.max(0,x.toString(2).length-53);return Math.log2(Number(x>>BigInt(s)))+s;}

function gate(n,M,g,u,cutoff,b,cap,budget=3600000000000n){
 if(![n,M,g,u,cutoff,b,cap].every(Number.isSafeInteger)||n<0||M<0||g<2||u<1||cutoff<0||cutoff>M||b<0||cap<1||b>Math.floor(n/(cap+1))||BigInt(g)*BigInt(cap)<BigInt(n)||typeof budget!=="bigint"||budget<1n)throw Error("invalid gate");
 const r=Math.max(0,b-u*cutoff);
 let D=0n;for(let i=0;i<=cutoff;i++)D+=choose(M,i);
 const visits=BigInt(u)*(D*(1n<<BigInt(r))*balancedSum(n-r,g)+balancedSum(n,g));
 return {g,u,cutoff,cap,witnesses:b,minAdviceBits:r,log2Visits:log2(visits),excluded:visits>budget,visits};
}

function boundary(clauses,colors,predicateColors){
 if(clauses.length!==predicateColors.length)throw Error("predicate placement");
 const b=new Set();
 for(let i=0;i<clauses.length;i++)for(const lit of clauses[i])if(colors[Math.abs(lit)-1]!==predicateColors[i])b.add(Math.abs(lit)-1);
 return [...b].sort((a,b)=>a-b);
}

function zeroDegreeScheme(n,clauses,colors,g){
 primalGraph(n,clauses);
 if(!Number.isSafeInteger(g)||g<2||colors.length!==n||colors.some(v=>!Number.isSafeInteger(v)||v<0||v>=g))throw Error("variable placement");
 const predicateColors=clauses.map(c=>{
  let counts=new Map();for(const lit of c){const s=colors[Math.abs(lit)-1];counts.set(s,(counts.get(s)||0)+1);}
  let best=0,m=0;for(const [s,v] of counts)if(v>m||(v===m&&s<best)){best=s;m=v;}return best;
 });
 const advice=boundary(clauses,colors,predicateColors),lookup=new Map(advice.map((v,i)=>[v,i]));
 const rows=clauses.map((c,i)=>c.map(lit=>{
  const v=Math.abs(lit)-1;
  return lookup.has(v)?{kind:"advice",index:lookup.get(v),v,positive:lit>0}:{kind:"direct",v,positive:lit>0};
 }));
 if(rows.some((r,i)=>r.some(t=>t.kind==="direct"&&colors[t.v]!==predicateColors[i])))throw Error("nonlocal term");
 const load=Array(g).fill(0),bits=Array(g).fill(0);for(const c of colors)load[c]++;for(const v of advice)bits[colors[v]]++;
 const adviceDomain=1n<<BigInt(advice.length);
 // Bucket traversal: a fixed advice label fixes all boundary variables; no indexing required.
 const visits=load.reduce((s,l,i)=>s+(1n<<BigInt(l+advice.length-bits[i])),0n);
 return {n,g,colors,predicateColors,advice,rows,load,bits,adviceDomain,visits};
}

function countZeroDegree(scheme,maxVisits=1000000n){
 const {n,g,colors,predicateColors,advice,rows}=scheme;
 if(scheme.visits>maxVisits)return {status:"excluded",reason:"assignment visit cap"};
 const fixed=new Set(advice),vars=Array.from({length:g},()=>[]),clauses=Array.from({length:g},()=>[]);
 for(let v=0;v<n;v++)if(!fixed.has(v))vars[colors[v]].push(v);
 for(let i=0;i<rows.length;i++)clauses[predicateColors[i]].push(rows[i]);
 const x=new Uint8Array(n);let count=0n,visits=0n;
 for(let a=0n;a<scheme.adviceDomain;a++){
  for(let i=0;i<advice.length;i++)x[advice[i]]=Number((a>>BigInt(i))&1n);
  let prod=1n;
  for(let s=0;s<g;s++){
   let local=0n,limit=1n<<BigInt(vars[s].length);
   for(let y=0n;y<limit;y++){
    for(let i=0;i<vars[s].length;i++)x[vars[s][i]]=Number((y>>BigInt(i))&1n);
    visits++;
    if(clauses[s].every(c=>c.some(t=>!!x[t.v]===t.positive)))local++;
   }
   prod*=local;
  }
  count+=prod;
 }
 if(visits!==scheme.visits)throw Error("visit count");
 return {status:"counted",count,visits};
}

function brute(n,clauses){let count=0n;for(let a=0n;a<(1n<<BigInt(n));a++)if(clauses.every(c=>c.some(l=>!!((a>>BigInt(Math.abs(l)-1))&1n)===(l>0))))count++;return count;}

function selfTest(){
 let cases=0;
 for(let seed=1;seed<=100;seed++){
  let x=seed;function rnd(n){x=(Math.imul(x,1664525)+1013904223)>>>0;return (x>>>8)%n;}
  const n=1+rnd(9),g=2+rnd(4),clauses=Array.from({length:rnd(12)},()=>Array.from({length:rnd(4)},()=>((rnd(2)?1:-1)*(1+rnd(n))))),colors=Array.from({length:n},()=>rnd(g));
  const s=zeroDegreeScheme(n,clauses,colors,g),actual=countZeroDegree(s);
  if(actual.status!=="counted"||actual.count!==brute(n,clauses))throw Error("count identity");
  const cap=Math.max(1,...s.load),adj=primalGraph(n,clauses),w=witnessPacking(adj,cap,4);
  if(!verifyPacking(adj,cap,w)||w.length>s.advice.length)throw Error("witness lower");
  if(w.length&&verifyPacking(adj,cap,[...w,w[0]]))throw Error("duplicate accepted");
  cases++;
 }
 return {cases};
}
function sweep(n=1000,seed=42){
 const clauses=regularFixture(n,seed),M=clauses.reduce((s,c)=>s+c.length,0),adj=primalGraph(n,clauses),out=[];
 for(const g of [32,48,64,128,256]){
  const cap=Math.ceil(n/g),groups=witnessPacking(adj,cap);
  if(!verifyPacking(adj,cap,groups))throw Error("invalid witness");
  out.push({g,cap,groups,rows:[0,1,2].filter(c=>c<=M).map(c=>gate(n,M,g,2,c,groups.length,cap))});
 }
 return out;
}
export {primalGraph,witnessPacking,verifyPacking,gate,zeroDegreeScheme,countZeroDegree,selfTest,sweep};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2);
 const result=args[0]==="--test"?selfTest():sweep(Number(args[1]||1000),Number(args[2]||42));
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
