// Single-level constant-weight advice for GIR, independent experiment.
// Based on the disjointness hints of Mazor and Pass (ECCC TR26-347).
// Exact integer scaling; no claims of integrated Lean correctness or bit cost.
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let x=1n;for(let i=1;i<=j;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}

function gcd(a,b){while(b){let c=a%b;a=b;b=c;}return a;}

function lcm(a,b){return a/gcd(a,b)*b;}

function parameters(k,r){
 if(!Number.isSafeInteger(k)||k<1||k>65536||!Number.isSafeInteger(r)||r<0||r>=k)throw Error("invalid k,r");
 const maxHint=choose(2*k-r,k),width=maxHint.toString(2).length,H=choose(2*k,r);
 return {k,r,L:choose(2*k,k),H,maxHint,width,B:BigInt(width)*H};
}

function scaledCoefficients(k,r){
 const divisors=Array.from({length:r+1},(_,j)=>choose(k-j,r-j));
 const scale=divisors.reduce(lcm,1n);
 // For fixed V of weight r, sum (-1)^|U| / binom(k-|U|,r-|U|) over U subset S∩V.
 const coefficients=Array.from({length:r+1},(_,m)=>{
  let c=0n;for(let j=0;j<=m;j++)c+=(j%2?-1n:1n)*choose(m,j)*(scale/divisors[j]);return c;
 });
 return {scale,coefficients};
}

function scaledCoefficientsFast(k,r){
 const divisors=Array.from({length:r+1},(_,j)=>choose(k-j,r-j));
 const scale=divisors.reduce(lcm,1n),coefficients=[scale/divisors[0]];
 for(let m=0;m<r;m++){
  const numerator=-coefficients[m]*BigInt(k-r+m),denominator=BigInt(r-m);
  if(numerator%denominator!==0n)throw Error("coefficient divisibility");
  coefficients.push(numerator/denominator);
 }
 return {scale,coefficients};
}

function popcount(x){let s=0;while(x){x&=x-1n;s++;}return s;}

function* slots(n,k,start=0,mask=0n){if(k===0){yield mask;return;}for(let i=start;i<=n-k;i++)yield* slots(n,k-1,i+1,mask|(1n<<BigInt(i)));}

function direct(r,S,T){
 const m=popcount(S&~T);return m<=r?0n:(r%2?1n:-1n)*choose(m-1,r);
}

function selfTestSingleLevel(){
 let cases=0,slotPairs=0,booleanCases=0;
 for(let k=1;k<=5;k++)for(let r=0;r<k;r++){
  const p=parameters(k,r),{scale,coefficients}=scaledCoefficients(k,r),masks=[...slots(2*k,k)],keys=[...slots(2*k,r)];
  const fast=scaledCoefficientsFast(k,r);
  if(fast.scale!==scale||coefficients.some((c,j)=>c!==fast.coefficients[j]))throw Error("fast coefficients");
  if(BigInt(keys.length)!==p.H||BigInt(masks.length)!==p.L)throw Error("cardinality");
  for(const V of keys){const c=masks.filter(T=>!(T&V)).length;if(BigInt(c)!==p.maxHint||BigInt(c)>=1n<<BigInt(p.width))throw Error("width");}
  for(const S of masks)for(const T of masks){
   let a=0n;for(const V of keys)if(!(T&V))a+=coefficients[popcount(S&V)];
   if(a+scale*direct(r,S,T)!==(S===T?scale:0n))throw Error("scaled identity");slotPairs++;
  }
  // Check actual split advice and full decoder on small occupied blocks.
  const Q=masks.slice(0,Math.min(6,masks.length));
  for(let x=0;x<2**Q.length;x++){
   let H=keys.map(V=>Q.reduce((s,T,j)=>s+(!(V&T)&&((x>>j)&1)?1n:0n),0n));
   for(let a=0;a<2*k;a++){
    const left=keys.map(V=>Q.reduce((s,T,j)=>s+(!(V&T)&&!(T&(1n<<BigInt(a)))&&((x>>j)&1)?1n:0n),0n));
    const right=keys.map(V=>Q.reduce((s,T,j)=>s+(!(V&T)&&!!(T&(1n<<BigInt(a)))&&((x>>j)&1)?1n:0n),0n));
    if(H.some((h,j)=>h!==left[j]+right[j]||h>p.maxHint))throw Error("split");
   }
   for(let i=0;i<Q.length;i++){
    let S=Q[i],y=keys.reduce((s,V,j)=>s+H[j]*coefficients[popcount(S&V)],0n);
    for(let j=0;j<Q.length;j++)y+=scale*direct(r,S,Q[j])*BigInt((x>>j)&1);
    if(y!==scale*BigInt((x>>i)&1))throw Error("occupied Boolean recovery");booleanCases++;
   }
  }
  cases++;
 }
 return {parameterCases:cases,slotPairs,booleanRecoveries:booleanCases};
}
export {parameters,scaledCoefficients,scaledCoefficientsFast,selfTestSingleLevel};
