// Practical GIR design gate. Visits are not machine operations or measured time.
// Only the proposed all-axis bucket traversal is assessed; no lower bound on GIR generally.
import {pathToFileURL} from "node:url";
import {estimate} from "./finite_parameter_optimizer.mjs";
function ceilLog2(x){return x<=1n?0:(x-1n).toString(2).length;}

function log2(x){if(x===0n)return null;let s=Math.max(0,x.toString(2).length-53);return Math.log2(Number(x>>BigInt(s)))+s;}

function choose(n,j){if(j<0||j>n)return 0n;let v=1n;for(let i=1;i<=j;i++)v=v*BigInt(n-i+1)/BigInt(i);return v;}

function regularFixture(n,seed=1){
 if(!Number.isSafeInteger(n)||n<3||n>1000000||!Number.isSafeInteger(seed))throw Error("invalid fixture");
 let state=seed>>>0;function random(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
 function permutation(){let v=Array.from({length:n},(_,i)=>i+1);for(let j=n-1;j>0;j--){let i=random()%(j+1);[v[i],v[j]]=[v[j],v[i]];}return v;}
 const ps=[permutation(),permutation(),permutation()];
 return Array.from({length:n},(_,i)=>ps.map(p=>((random()>>>16)&1)?p[i]:-p[i]));
}

function budget({seconds=3600,visitsPerSecond=1000000000,memoryBytes=32*1024**3,bytesPerBucketEntry=16}={}){
 for(const x of [seconds,visitsPerSecond,memoryBytes,bytesPerBucketEntry])if(!Number.isSafeInteger(x)||x<1)throw Error("invalid budget");
 return {maxVisits:BigInt(seconds)*BigInt(visitsPerSecond),maxEntries:BigInt(memoryBytes)/BigInt(bytesPerBucketEntry),seconds,visitsPerSecond,memoryBytes,bytesPerBucketEntry};
}

function structuralGate(n,M,g,u,cutoff,b=budget()){
 if(![n,M,g,u,cutoff].every(Number.isSafeInteger)||n<0||M<0||g<2||u<1||cutoff<0||cutoff>M)throw Error("invalid structural gate");
 const f=Math.floor(n/g),r=n%g;
 const E=BigInt(g-r)*(1n<<BigInt(f))+BigInt(r)*(1n<<BigInt(f+1));
 let D=0n;for(let j=0;j<=cutoff;j++)D+=choose(M,j);
 const lower=BigInt(u)*E*(D+1n),peakEntries=E;
 return {n,M,g,u,cutoff,lower,log2Lower:log2(lower),peakEntries,visitsPossible:lower<=b.maxVisits,materializedIndexPossible:peakEntries<=b.maxEntries};
}

function assess(c,b=budget()){
 if(c.status!=="estimated"||c.crossResult?.status!=="estimated")return {status:"evaluation-excluded",reason:c.reason||c.crossResult?.reason||"missing cross domain"};
 let lower=0n,upper=c.crossResult.bucketVisits+c.crossResult.bucketPreparationVisits;
 let axes=[];
 for(let a=0;a<c.u;a++){
  const rank=c.crossResult.axes[a].clusters.map(x=>x.rankLower);
  if(rank.some((x,s)=>!Number.isSafeInteger(x)||x<0||x>c.load[a][s]))throw Error("missing or invalid rank");
  const sum=rank.reduce((s,r)=>s+r,0);
  let local=0n;for(let s=0;s<c.g;s++)local+=1n<<BigInt(c.load[a][s]+sum-rank[s]);
  lower+=local*c.D+c.E[a];
  axes.push({axis:a,rankSum:sum,clusterMax:Math.max(...c.load[a]),log2Lower:log2(local*c.D+c.E[a])});
 }
 if(lower>upper)throw Error("inconsistent rank/upper bounds");
 const peakEntries=c.E.reduce((m,x)=>m>x?m:x,0n);
 return {status:lower>b.maxVisits?"visit-model-impossible":upper<=b.maxVisits?"visit-model-within-budget":"undetermined",g:c.g,k:c.k,r:c.r,order:c.order,placement:c.placement,cutoff:c.cutoff,lower,upper,log2Lower:log2(lower),log2Upper:log2(upper),peakEntries,materializedIndexPossible:peakEntries<=b.maxEntries,axes};
}

function selfTestGate(){
 const b=budget();
 if(b.maxVisits!==3600000000000n||b.maxEntries!==2147483648n)throw Error("budget");
 const cases=[];
 for(const g of [16,24,32,48,64,128,256])for(const cutoff of [0,1,2,3,4])cases.push(structuralGate(1000,3000,g,2,cutoff,b));
 const p=regularFixture(1000,42),degree=Array(1000).fill(0);
 for(const row of p)for(const x of row)degree[Math.abs(x)-1]++;
 if(!degree.every(x=>x===3)||JSON.stringify(p)!==JSON.stringify(regularFixture(1000,42)))throw Error("fixture");
 const c={status:"estimated",g:2,k:1,r:0,u:2,cutoff:0,D:1n,E:[8n,8n],load:[[2,2],[2,2]],crossResult:{status:"estimated",bucketVisits:64n,bucketPreparationVisits:16n,axes:Array.from({length:2},()=>({clusters:[{rankLower:2},{rankLower:2}]}))}};
 if(assess(c,b).lower!==80n)throw Error("injective rank");
 return {cases:cases.length,visitFeasible:cases.filter(c=>c.visitsPossible).length,fixtureDegree:3};
}

function benchmark(estimate,n=1000,seed=42){
 const clauses=regularFixture(n,seed),b=budget(),results=[];
 for(const g of [32,64,128])for(const k of [1,2,3])for(const r of [0,k-1].filter((x,i,a)=>a.indexOf(x)===i))for(const placement of ["type","greedy"]){
  const structural=structuralGate(n,3*n,g,2*k,0,b);
  if(!structural.visitsPossible){results.push({g,k,r,placement,status:"structural-exclusion"});continue;}
  const c=estimate(n,clauses,{g,k,r,placement,order:"balanced",cross:true,maxJointStates:64,maxJointPairs:4096,maxJointCells:20000,crossLimits:{maxStates:64,maxSeparator:0,maxCells:200000}});
  results.push({...assess(c,b),g,k,r,placement});
 }
 return results;
}
export {regularFixture,budget,structuralGate,assess,selfTestGate,benchmark};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2),b=budget();
 let result;
 if(args[0]==="--test")result=selfTestGate();
 else if(args[0]==="--benchmark")result=benchmark(estimate,Number(args[1]||1000),Number(args[2]||42));
 else result=[16,24,32,48,64,128,256].flatMap(g=>[0,1,2,3,4].map(c=>structuralGate(1000,3000,g,2,c,b)));
 console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
