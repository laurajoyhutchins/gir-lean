// Fixed-axis GIR interface graph and exact contraction-plan resource envelopes.
// Independent experiment; tagged side representations, not minimal advice images.
// The plan evaluator gives certified table cardinality bounds, not lower bounds
// on actual support, runtime, or the best possible contraction order.
import {pathToFileURL} from "node:url";
import {regularFixture} from "./practical_resource_gate.mjs";
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}

function prefix(n,k){let z=1n,x=1n;for(let i=1;i<=Math.min(n,k);i++){x=x*BigInt(n-i+1)/BigInt(i);z+=x;}return z;}

function log2(x){if(x<1n)throw Error("positive count required");let s=Math.max(0,x.toString(2).length-53);return Math.log2(Number(x>>BigInt(s)))+s;}

function address(i,g,u){let a=[];for(let j=0;j<u;j++){a.push(i%g);i=Math.floor(i/g);}for(let j=1;j<u;j++)a[j]=(a[j]+a[0])%g;return a;}

function* masks(u,k,start=0,m=0n){if(!k){yield m;return;}for(let i=start;i<=u-k;i++)yield* masks(u,k-1,i+1,m|(1n<<BigInt(i)));}

function popcount(x){let z=0;while(x){x&=x-1n;z++;}return z;}

function layout(n,clauses,g,k,r,placement="type"){
 if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(g)||g<2||g>256||!Number.isSafeInteger(k)||k<1||k>6||!Number.isSafeInteger(r)||r<0||r>=k)throw Error("invalid parameters");
 if(!["type","plurality","spread"].includes(placement))throw Error("invalid placement");
 const u=2*k,L=choose(u,k),vars=Array.from({length:n},(_,i)=>address(i,g,u)),types=new Map(),pairs=new Map(),blocks=new Map(),slots=[...masks(u,k)];
 let degree=0,load=new Uint8Array(n),M=0,ci=0;
 for(const clause of clauses){
  if(clause.length>3)throw Error("width");
  const ids=clause.map(l=>{if(!Number.isSafeInteger(l)||!l||Math.abs(l)>n)throw Error("literal");let v=Math.abs(l)-1;if(++load[v]>3)throw Error("occurrence");return v;});
  const type=ids.map(v=>vars[v].join(",")).sort().join(";"),rank=types.get(type)||0;types.set(type,rank+1);
  const y=placement==="type"?address(rank,g,u):placement==="spread"?address(ci,g,u):Array.from({length:u},(_,a)=>{
    const counts=new Map();for(const v of ids){const c=vars[v][a];counts.set(c,(counts.get(c)||0)+1);}
    return [...counts].sort((x,z)=>z[1]-x[1]||((x[0]-ci%g+g)%g)-((z[0]-ci%g+g)%g))[0]?.[0]??0;
   });
   ci++;
  for(const v of ids){
   let x=vars[v],key=x.join(",")+";"+y.join(","),i=pairs.get(key)||0;pairs.set(key,i+1);
   const S=slots[Number(BigInt(i)%L)],left=[],right=[];
   for(let a=0;a<u;a++){const bit=(S>>BigInt(a))&1n;left.push(bit?y[a]:x[a]);right.push(bit?x[a]:y[a]);}
   const bkey=BigInt(i)/L+":"+left.join(",")+";"+right.join(",");
   if(!blocks.has(bkey))blocks.set(bkey,{left,right,slots:[]});
   blocks.get(bkey).slots.push({v,y,S,id:M++});
  }
 }
 for(const b of blocks.values()){
  if(new Set(b.slots.map(t=>t.S)).size!==b.slots.length)throw Error("collision");
  for(const t of b.slots){
   const row=new Map();
   for(const z of b.slots){const m=popcount(t.S&~z.S);if(m>r)row.set(z.v,(row.get(z.v)||0n)+(r%2?1n:-1n)*choose(m-1,r));}
   t.remote=Array(u).fill(false);let d=0;
   for(const [v,c] of row)if(c){
    let w=0;for(let a=0;a<u;a++){if(vars[v][a]!==t.y[a]&&vars[v][a]!==vars[t.v][a])throw Error("two-local");if(vars[v][a]!==t.y[a]){t.remote[a]=true;w++;}}
    d=Math.max(d,w);
   }
   degree+=d;
  }
 }
 return {n,g,k,r,placement,u,M,vars,blocks:[...blocks.values()],degree,cutoff:Math.ceil(degree/u)};
}

function interfaces(p,axis){
 const edges=new Map(),local=Array.from({length:p.g},()=>({bits:0,variables:0}));
 for(const v of p.vars)local[v[axis]].variables++;
 for(const b of p.blocks){
  const l=b.left[axis],r=b.right[axis],a=Math.min(l,r),z=Math.max(l,r);
  const side=[new Set(),new Set()];
  let remote=0;
  for(const t of b.slots){
   const j=Number((t.S>>BigInt(axis))&1n);side[j].add(t.v);
   if(p.vars[t.v][axis]!==[l,r][j]||t.y[axis]!==[r,l][j])throw Error("swap labels");
   if(t.remote[axis])remote++;
  }
  // Encode each side by its distinct Boolean input bits. This is a tagged
  // surjective representation of the actual side hint image, not its minimum size.
  // Tags must be checked in the local fibre, exactly one per assignment.
  const bits=side[0].size+side[1].size;
  if(a===z){if(remote)throw Error("same-cluster remote");continue;}
  const key=a+":"+z;
  if(!edges.has(key))edges.set(key,{a,z,bits:0,remote:0,blocks:0,tags:new Set()});
  const e=edges.get(key);for(const v of side[0])e.tags.add(v);for(const v of side[1])e.tags.add(v);e.bits=e.tags.size;e.remote+=remote;e.blocks++;
 }
 return {g:p.g,axis,edges:[...edges.values()].map(({tags,...e})=>({...e,tags:[...tags]})),local,varColors:p.vars.map(v=>v[axis]),cutoff:p.cutoff};
}

function bound(bits,remote,cutoff){return (1n<<BigInt(bits))*prefix(remote,cutoff);}

function evaluatePlan(net,plan){
 const {g,edges,local,cutoff}=net;
 const groups=new Map(Array.from({length:g},(_,i)=>[i,new Set([i])]));
 const incident=S=>edges.filter(e=>S.has(e.a)!==S.has(e.z));
 const costs=es=>({bits:es.every(e=>Array.isArray(e.tags))?new Set(es.flatMap(e=>e.tags)).size:es.reduce((s,e)=>s+e.bits,0),remote:es.reduce((s,e)=>s+e.remote,0)});
 const weight=es=>{const x=costs(es);return bound(x.bits,x.remote,cutoff);};
 let peak=1n,joinPeak=1n,initial=1n,localWork=0n;
 for(let i=0;i<g;i++){let es=incident(groups.get(i)),c=costs(es),w=bound(c.bits,c.remote,cutoff);if(w>initial)initial=w;if(w>peak)peak=w;const ownTags=new Set(es.flatMap(e=>(e.tags||[])).filter(v=>net.varColors?.[v]===i)).size;
   localWork+=(w>>BigInt(ownTags))*(1n<<BigInt(local[i].bits+local[i].variables));}
 let steps=[];
 function pair(a,b){
  const A=groups.get(a),B=groups.get(b);
  const U=new Set([...A,...B]),before=[...new Set([...incident(A),...incident(B)])],after=incident(U);
  return {a,b,U,before,after,join:weight(before),out:weight(after)};
 }
 while(groups.size>1){
  let p;
  if(plan){let s=plan[steps.length];if(!s||s.length!==2||!groups.has(s[0])||!groups.has(s[1])||s[0]===s[1])throw Error("bad plan");p=pair(...s);}
  else{
   // Consider adjacent groups only; disconnected components can be merged for free.
   const owner=new Map();for(const [id,S] of groups)for(const v of S)owner.set(v,id);
   const candidates=new Map();for(const e of edges){let a=owner.get(e.a),b=owner.get(e.z);if(a===b)continue;if(a>b)[a,b]=[b,a];candidates.set(a+":"+b,[a,b]);}
   if(!candidates.size){const [a,b]=groups.keys();candidates.set(a+":"+b,[a,b]);}
   for(const [a,b] of candidates.values()){
    const q=pair(a,b);
    if(!p||q.join<p.join||(q.join===p.join&&(q.out<p.out||(q.out===p.out&&(a<p.a||(a===p.a&&b<p.b))))))p=q;
   }
  }
  if(p.join>joinPeak)joinPeak=p.join;if(p.out>peak)peak=p.out;
  steps.push([p.a,p.b]);groups.set(p.a,p.U);groups.delete(p.b);
 }
 if(plan&&steps.length!==plan.length)throw Error("plan length");
 return {steps,initial,peak,joinPeak,localWork,log2Initial:log2(initial),log2Peak:log2(peak),log2JoinPeak:log2(joinPeak),log2LocalWork:log2(localWork)};
}

function selfTest(){
 const assert=(x,m)=>{if(!x)throw Error(m);};
 // path with one binary advice label and one selection bit per edge,
 // cutoff zero vs full cutoff. The greedy plan should keep at most two
 // interfaces in a join; verify the same plan with the checker.
 for(const c of [0,1,8]){
  const net={g:8,cutoff:c,local:Array.from({length:8},()=>({bits:0,variables:1})),edges:Array.from({length:7},(_,a)=>({a,z:a+1,bits:1,remote:1}))};
  const p=evaluatePlan(net),q=evaluatePlan(net,p.steps);
  assert(p.joinPeak===q.joinPeak&&p.peak===q.peak,"plan check");
  assert(p.joinPeak<=bound(2,2,c),"path join");
 }
 let cases=0;
 for(let seed=1;seed<=60;seed++){
  let st=seed;function rnd(n){st=(Math.imul(st,1664525)+1013904223)>>>0;return (st>>>8)%n;}
  const n=3+rnd(9),g=2+rnd(5),k=1+rnd(3),r=rnd(k),cs=Array.from({length:n},(_,i)=>[i+1,(i+1)%n+1,(i+2)%n+1]);
  const p=layout(n,cs,g,k,r,["type","plurality","spread"][seed%3]);
  for(let a=0;a<p.u;a++){
   const net=interfaces(p,a),q=evaluatePlan(net),check=evaluatePlan(net,q.steps);
   assert(q.peak===check.peak&&q.joinPeak===check.joinPeak,"certificate replay");
   const tagged=net.edges.reduce((s,e)=>s+e.bits,0),remote=net.edges.reduce((s,e)=>s+e.remote,0);
   assert(q.joinPeak<=bound(tagged,remote,p.cutoff),"global interface bound");
   cases++;
  }
 }
 return {cases};
}
function sweep(n=1000,seed=42){
 const cs=regularFixture(n,seed),rows=[];
 for(const g of [32,64,128])for(const k of [1,2,3])for(const r of [...new Set([0,k-1])])for(const placement of ["type","plurality","spread"]){
  const p=layout(n,cs,g,k,r,placement),axes=[];
  for(let a=0;a<p.u;a++){
   const net=interfaces(p,a),plan=evaluatePlan(net);
   axes.push({a,edges:net.edges.length,tagBits:net.edges.reduce((s,e)=>s+e.bits,0),remote:net.edges.reduce((s,e)=>s+e.remote,0),...plan});
  }
  rows.push({g,k,r,placement,cutoff:p.cutoff,axes});
 }
 return rows;
}
export {layout,interfaces,bound,evaluatePlan,selfTest,sweep};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2),result=args[0]==="--test"?selfTest():sweep(Number(args[1]||1000),Number(args[2]||42));
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
