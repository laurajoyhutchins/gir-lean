// Experimental deterministic predicate load balancing for GIR.
// Mazor and Pass (ECCC TR26-347); see GIR geographic construction.
// Exact rational floating-variable rounding, no external dependencies.
// Dense nullspace is a reference algorithm, not an optimized executable or Lean theorem.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a;}

function nullDirection(matrix,n){
  const A=matrix.map(r=>r.map(BigInt)),piv=[];let row=0;
  for(let col=0;col<n&&row<A.length;col++){
    let j=row;while(j<A.length&&!A[j][col])j++;
    if(j===A.length)continue;
    [A[row],A[j]]=[A[j],A[row]];
    for(let i=row+1;i<A.length;i++)if(A[i][col]){
      const p=A[row][col],q=A[i][col],d=gcd(p,q);
      for(let c=col;c<n;c++)A[i][c]=(p/d)*A[i][c]-(q/d)*A[row][c];
      let h=0n;for(let c=col;c<n;c++)h=gcd(h,A[i][c]);
      if(h>1n)for(let c=col;c<n;c++)A[i][c]/=h;
    }
    piv.push(col);row++;
  }
  const free=Array.from({length:n},(_,i)=>i).find(i=>!piv.includes(i));
  if(free===undefined)throw Error("no nullspace");
  let x=Array(n).fill(0n);x[free]=1n;
  for(let i=piv.length-1;i>=0;i--){
    const c=piv[i],p=A[i][c];let s=0n;
    for(let j=c+1;j<n;j++)s+=A[i][j]*x[j];
    const d=gcd(p,s);x=x.map(z=>z*(p/d));x[c]=-s/d;
    let h=0n;for(const z of x)h=gcd(h,z);if(h>1n)x=x.map(z=>z/h);
  }
  if(!x.some(Boolean)||matrix.some(r=>r.reduce((s,v,i)=>s+BigInt(v)*x[i],0n)!==0n))throw Error("invalid direction");
  return x;
}

function weightedRows(predicates){
  let rows=new Map();
  for(let i=0;i<predicates.length;i++){
    if(predicates[i].length>3)throw Error("predicate degree exceeds three");
    for(const v of predicates[i]){
      if(!rows.has(v))rows.set(v,new Map());
      const row=rows.get(v);row.set(i,(row.get(i)||0)+1);
    }
  }
  return rows;
}

function splitPredicates(predicates,p,q,stats={steps:0,maxFractional:0,maxDenBits:0}){
  if(!Number.isSafeInteger(p)||!Number.isSafeInteger(q)||p<=0||p>=q)throw Error("invalid split ratio");
  const rows=weightedRows(predicates),n=predicates.length;
  let D=BigInt(q),x=Array(n).fill(BigInt(p));
  for(;;){
    const F=[];for(let i=0;i<n;i++)if(x[i]!==0n&&x[i]!==D)F.push(i);
    if(!F.length)break;
    stats.maxFractional=Math.max(stats.maxFractional,F.length);
    const active=[];
    for(const r of rows.values()){
      let a=F.map(i=>r.get(i)||0);
      if(a.reduce((s,v)=>s+v,0)>3)active.push(a);
    }
    if(active.length>=F.length)throw Error("sparsity invariant");
    const dir=nullDirection(active,F.length);
    let a=null,b=null;
    for(let j=0;j<F.length;j++){
      if(!dir[j])continue;
      const num=dir[j]>0n?D-x[F[j]]:x[F[j]],den=dir[j]>0n?dir[j]:-dir[j];
      if(a===null||num*b<a*den){a=num;b=den;}
    }
    if(a===null||a<=0n)throw Error("step");
    x=x.map(z=>z*b);
    for(let j=0;j<F.length;j++)x[F[j]]+=a*dir[j];
    D*=b;
    let h=D;for(const z of x)h=gcd(h,z);
    D/=h;x=x.map(z=>z/h);
    if(x.some(z=>z<0n||z>D))throw Error("outside cube");
    stats.steps++;stats.maxDenBits=Math.max(stats.maxDenBits,D.toString(2).length);
    if(stats.steps>1000000)throw Error("rounding step cap");
  }
  const left=[],right=[];
  for(let i=0;i<n;i++)(x[i]===D?left:right).push(i);
  for(const row of rows.values()){
    let total=0,load=0;for(const [i,w] of row){total+=w;if(x[i]===D)load+=w;}
    if(Math.abs(q*load-p*total)>3*q)throw Error("split discrepancy");
  }
  return {left,right,stats};
}

function balancePredicates(predicates,K){
  if(!Number.isSafeInteger(K)||K<1)throw Error("invalid color count");
  const stats={steps:0,maxFractional:0,maxDenBits:0},colors=Array(predicates.length);
  function recurse(ids,lo,k){
    if(!ids.length)return;
    if(k===1){for(const i of ids)colors[i]=lo;return;}
    const p=Math.floor(k/2),s=splitPredicates(ids.map(i=>predicates[i]),p,k,stats);
    recurse(s.left.map(i=>ids[i]),lo,p);
    recurse(s.right.map(i=>ids[i]),lo+p,k-p);
  }
  recurse(predicates.map((_,i)=>i),0,K);
  const D=(BigInt(K)&(BigInt(K)-1n))===0n?6:9;
  for(const r of weightedRows(predicates).values()){
    let total=0,loads=new Map();
    for(const [i,w] of r){total+=w;loads.set(colors[i],(loads.get(colors[i])||0)+w);}
    for(const x of loads.values())if(BigInt(K)*BigInt(x)>BigInt(total)+BigInt(K)*BigInt(D))throw Error("global load discrepancy");
    if(loads.size<K&&BigInt(total)>BigInt(K)*BigInt(D))throw Error("empty color discrepancy");
  }
  return {colors,stats,discrepancy:D};
}

function greedyBalance(predicates,K){
  if(!Number.isSafeInteger(K)||K<1)throw Error("invalid color count");
  const rows=weightedRows(predicates),total=new Map();
  for(const [v,r] of rows)total.set(v,[...r.values()].reduce((s,w)=>s+w,0));
  let loads=new Map(),colors=[];
  for(const p of predicates){
    let mult=new Map();for(const v of p)mult.set(v,(mult.get(v)||0)+1);
    let c=0;
    for(;c<K;c++){
      if([...mult].every(([v,m])=>(loads.get(v)?.get(c)||0)+m<=Math.ceil(3*total.get(v)/K)+2))break;
    }
    if(c===K)throw Error("greedy capacity");
    colors.push(c);
    for(const [v,m] of mult){if(!loads.has(v))loads.set(v,new Map());const r=loads.get(v);r.set(c,(r.get(c)||0)+m);}
  }
  return colors;
}

function selfTestPlacement(){
  let cases=0,largestDen=0,steps=0;
  for(let seed=1;seed<=80;seed++){
    let x=seed;const rnd=m=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x%m;};
    let n=1+rnd(18),K=1+rnd(9),ps=Array.from({length:n},()=>Array.from({length:rnd(4)},()=>rnd(6)));
    for(const k of [K,2,4]){
      let b=balancePredicates(ps,k),g=greedyBalance(ps,k);
      if(b.colors.length!==n||g.length!==n||b.colors.some(c=>c<0||c>=k))throw Error("color range");
      for(const row of weightedRows(ps).values()){
        const total=[...row.values()].reduce((s,w)=>s+w,0);
        for(let c=0;c<k;c++){
          let bload=0,gload=0;for(const [i,w] of row){if(b.colors[i]===c)bload+=w;if(g[i]===c)gload+=w;}
          if(Math.abs(k*bload-total)>k*b.discrepancy||gload>Math.ceil(3*total/k)+2)throw Error("load guarantee");
        }
      }
      largestDen=Math.max(largestDen,b.stats.maxDenBits);steps+=b.stats.steps;cases++;
    }
  }
  return {cases,largestDen,steps};
}
export {balancePredicates,greedyBalance,splitPredicates,selfTestPlacement};
