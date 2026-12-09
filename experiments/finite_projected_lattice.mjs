// Exact integer row-lattice factorization for projected GIR linear forms.
// No rational decoder or division in the counting path.
// Unimodular row operations and coefficientwise reconstruction certificates.
// Experimental finite caps; no Lean qualification.
import {pathToFileURL} from "node:url";
function egcd(a,b){
 let x=a<0n?-a:a,y=b<0n?-b:b,s=1n,t=0n,u=0n,v=1n;
 while(y){const q=x/y;[x,y]=[y,x-q*y];[s,u]=[u,s-q*u];[t,v]=[v,t-q*v];}
 return [x,a<0n?-s:s,b<0n?-t:t];
}

function integerRowBasis(rows,{maxCells=200000,maxBits=128,track=false}={}){
 if(!Number.isSafeInteger(maxCells)||maxCells<1||!Number.isSafeInteger(maxBits)||maxBits<1)throw Error("invalid limits");
 const m=rows.length,n=m?rows[0].length:0;
 if(rows.some(r=>r.length!==n||r.some(x=>typeof x!=="bigint")))throw Error("matrix");
 if(m*n+(track?m*m:0)>maxCells)return {status:"excluded",reason:"matrix cap"};
 const A=rows.map(r=>[...r]),pivots=[],T=track?Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>i===j?1n:0n)):null;
 function check(r){return r.every(x=>(x<0n?-x:x).toString(2).length<=maxBits);}
 if(A.some(r=>!check(r)))return {status:"excluded",reason:"input coefficient cap"};
 let i=0;
 for(let j=0;j<n&&i<m;j++){
  let p=-1;
  for(let h=i;h<m;h++)if(A[h][j]!==0n&&(p<0||(A[h][j]<0n?-A[h][j]:A[h][j])<(A[p][j]<0n?-A[p][j]:A[p][j])))p=h;
  if(p<0)continue;
  [A[i],A[p]]=[A[p],A[i]];if(T)[T[i],T[p]]=[T[p],T[i]];
  for(let h=i+1;h<m;h++)if(A[h][j]){
   const a=A[i][j],b=A[h][j],[g,s,t]=egcd(a,b),r=A[i],q=A[h];
   A[i]=r.map((x,k)=>s*x+t*q[k]);A[h]=r.map((x,k)=>(-b/g)*x+(a/g)*q[k]);
   if(T){const r=T[i],q=T[h];T[i]=r.map((x,k)=>s*x+t*q[k]);T[h]=r.map((x,k)=>(-b/g)*x+(a/g)*q[k]);if(!check(T[i])||!check(T[h]))return {status:"excluded",reason:"transform coefficient cap"};}
   if(!check(A[i])||!check(A[h]))return {status:"excluded",reason:"intermediate coefficient cap"};
   if(A[i][j]!==g||A[h][j]!==0n)throw Error("pivot invariant");
  }
  if(A[i][j]<0n){A[i]=A[i].map(x=>-x);if(T)T[i]=T[i].map(x=>-x);}
  pivots.push(j);i++;
 }
 const basis=A.slice(0,i);
 const coordinates=[];
 for(const orig of rows){
  let rest=[...orig],cs=[];
  for(let k=0;k<i;k++){
   const j=pivots[k],d=basis[k][j];
   if(rest[j]%d)throw Error("nonintegral lattice coordinate");
   const c=rest[j]/d;cs.push(c);rest=rest.map((x,h)=>x-c*basis[k][h]);
   if(!check(rest)||!check(cs))return {status:"excluded",reason:"reconstruction coefficient cap"};
  }
  if(rest.some(x=>x))throw Error("nonzero residual");
  coordinates.push(cs);
 }
 if(!verifyFactorization(rows,basis,coordinates))throw Error("factorization certificate");
 const transform=T?T.slice(0,i):undefined;
 if(transform&&i&&!verifyFactorization(basis,rows,transform))throw Error("transform certificate");
 return {status:"factored",basis,coordinates,pivots,rank:i,transform};
}

function verifyFactorization(rows,basis,coordinates){
 const n=rows[0]?.length??0;
 return coordinates.length===rows.length&&basis.every(r=>r.length===n)&&coordinates.every(r=>r.length===basis.length)&&rows.every((r,i)=>r.length===n&&r.every((v,j)=>v===basis.reduce((s,b,k)=>s+coordinates[i][k]*b[j],0n)));
}

function projectedBasis(rawRows,{maxCells=200000,maxBits=128,maxWeight=100000}={}){
 if(!Number.isSafeInteger(maxWeight)||maxWeight<1||!Number.isSafeInteger(maxCells)||maxCells<1)throw Error("invalid projected basis limits");
 const vs=[...new Set(rawRows.flatMap(row=>[...row.keys()]))].sort((a,b)=>a-b);
 const ids=[],rows=[];
 for(let i=0;i<rawRows.length;i++){
  const row=rawRows[i],keys=[...new Set([...row.values()].flatMap(p=>[...p.keys()]))].sort();
  for(const key of keys){if((rows.length+1)*vs.length>maxCells)return {status:"excluded",reason:"matrix cap"};ids.push({i,key});rows.push(vs.map(v=>row.get(v)?.get(key)||0n));}
 }
 if(!rows.length)return {status:"factored",basis:[],rows:rawRows.map(()=>new Map()),rank:0,scalarRows:0};
 const f=integerRowBasis(rows,{maxCells,maxBits});if(f.status!=="factored")return f;
 const forms=[];
 for(const b of f.basis){
  if(b.reduce((s,x)=>s+(x<0n?-x:x),0n)>BigInt(maxWeight))return {status:"excluded",reason:"scalar form weight cap"};
  forms.push(new Map(vs.flatMap((v,j)=>b[j]===0n?[]:[[v,Number(b[j])]])));
 }
 const out=rawRows.map(()=>new Map());
 for(let h=0;h<ids.length;h++){const {i,key}=ids[h];for(let k=0;k<f.rank;k++){const c=f.coordinates[h][k];if(c){if(!out[i].has(k))out[i].set(k,new Map());out[i].get(k).set(key,c);}}}
 return {status:"factored",basis:forms,rows:out,rank:f.rank,scalarRows:rows.length};
}

function selfTestBasis(){
 let cases=0,checks=0;
 for(let seed=1;seed<=300;seed++){
  let st=seed;const rnd=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;};
  const n=1+rnd(8),d=1+rnd(4),m=1+rnd(10),B=Array.from({length:d},()=>Array.from({length:n},()=>BigInt(rnd(9)-4))),U=Array.from({length:m},()=>Array.from({length:d},()=>BigInt(rnd(7)-3)));
  const rows=U.map(r=>Array.from({length:n},(_,j)=>r.reduce((s,c,k)=>s+c*B[k][j],0n)));
  const f=integerRowBasis(rows,{track:true});
  if(f.status!=="factored"||f.rank>d||!verifyFactorization(rows,f.basis,f.coordinates)||(f.rank&&!verifyFactorization(f.basis,rows,f.transform)))throw Error("matrix identity");
  const bad=f.coordinates.map(r=>[...r]);if(f.rank){bad[0][0]++;if(verifyFactorization(rows,f.basis,bad))throw Error("mutation accepted");}
  cases++;checks+=m*n;
 }
 const f=integerRowBasis([[2n,4n],[3n,6n]]);if(f.rank!==1||f.basis[0][0]!==1n||f.coordinates[0][0]!==2n||f.coordinates[1][0]!==3n)throw Error("gcd lattice test");
 const z=integerRowBasis([[0n,0n]]);if(z.rank!==0)throw Error("zero");
 if(integerRowBasis([[1n,2n]],{maxCells:1}).status!=="excluded")throw Error("cap");
 return {cases,checks};
}

function* masks(u,k,start=0,x=0n){if(!k){yield x;return;}for(let i=start;i<=u-k;i++)yield* masks(u,k-1,i+1,x|(1n<<BigInt(i)));}
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}
function choose(n,j){if(j<0||j>n)return 0n;let x=1n;for(let i=1;i<=j;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}
function firstAxisRankTests(){
 const results=[];
 for(let k=1;k<=4;k++){
  const ss=[...masks(2*k,k)];
  for(let r=0;r<k;r++){
   const rows=ss.map(S=>ss.map(T=>((S^T)&1n)?0n:S===T?1n:pc(S&~T)<=r?0n:(r%2?-1n:1n)*choose(pc(S&~T)-1,r)));
   // Independent actual alternating prefix on the same-side entries.
   for(let i=0;i<ss.length;i++)for(let j=0;j<ss.length;j++){
    const S=ss[i],T=ss[j];let h=0n;
    for(let U=S;;U=(U-1n)&S){if(pc(U)<=r&&!(U&T))h+=pc(U)%2?-1n:1n;if(!U)break;}
    const c=((S^T)&1n)?(S===T?1n:0n):h;
    if(rows[i][j]!==c)throw Error("first-axis coefficient");
   }
   const f=integerRowBasis(rows),upper=2n*choose(2*k-1,r);
   if(f.status!=="factored"||BigInt(f.rank)>upper)throw Error("rank bound");
   results.push({k,r,capacity:ss.length,rank:f.rank,upper:Number(upper)});
  }
 }
 return results;
}

export {integerRowBasis,verifyFactorization,projectedBasis,selfTestBasis,firstAxisRankTests};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)console.log(process.argv[2]==="--first-axis"?firstAxisRankTests():selfTestBasis());
