// Finite symbolic enumeration envelope, not a bit-time theorem.
// Construction: Mazor and Pass (ECCC TR26-347); GIR retrieval/complexity blueprint.
// All rate and threshold decisions are exact BigInt inequalities; logs are reporting only.
// No addresses, slots, hint tuples, or assignments are enumerated.
// Optional extraBits/extraDegree are hypothetical overhead factors 2^c(n+2)^d.
import {pathToFileURL} from "node:url";
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let x=1n;for(let i=1;i<=j;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}

function prefix(n,r){let x=1n,s=1n;for(let j=1;j<=r;j++){x=x*BigInt(n-j+1)/BigInt(j);s+=x;}return s;}

function ceilDiv(a,b){return (a+b-1n)/b;}

function ceilLog2(x){if(x<1n)throw Error("positive integer required");return x===1n?0:(x-1n).toString(2).length;}

function log2(x){const s=Math.max(0,x.toString(2).length-53);return Math.log2(Number(x>>BigInt(s)))+s;}

function ratio(a,b){if(!a)return 0;return 2**(log2(a)-log2(b));}

function ceilLogRatio(a,b){
  if(a<b||b<1n)throw Error("expected ratio >=1");
  let j=Math.max(0,a.toString(2).length-b.toString(2).length);
  return a<=b<<BigInt(j)?j:j+1;
}

function entropyNumerator(k,t){
  if(t===0||t===k)return 0;
  const K=BigInt(k),T=BigInt(t);
  return ceilLogRatio(K**K,T**T*(K-T)**(K-T));
}

function retrieval(k,t){
  if(!Number.isSafeInteger(k)||k<1||k>65536||!Number.isSafeInteger(t)||t<0||t>=k||2*t>k)throw Error("invalid k,t");
  const r=k-1-t,L=choose(2*k,k),B=BigInt(2*k+1)*prefix(2*k,r),h=entropyNumerator(k,t);
  return {k,t,r,L,B,h};
}

function padding(K,L,refined,loadBalanced=false){
  if(loadBalanced){const discrepancy=(K&(K-1n))===0n?6n:9n;return 3n*K+K*K*(discrepancy+L);}
  const W=1n+(K+1n)+(K+1n)*(K+2n)/2n;
  return 3n*K+K*K*(refined?W:3n*(1n+K+K*K+K*K*K))+K*K*L;
}

function certificate(p,g,{refined=false,loadBalanced=false,extraBits=0,extraDegree=0}={}){
  if(!Number.isSafeInteger(g)||g<2||g>1024||!Number.isSafeInteger(extraBits)||extraBits<0||!Number.isSafeInteger(extraDegree)||extraDegree<0)throw Error("invalid g or overhead");
  const {k,t,r,L,B,h}=p,G=BigInt(g),K0=BigInt(k),u=2*k;
  // Rate = 6 B/L + 3 ceil(k H(t/k))/k + 1/g.
  const den=L*K0*G,num=6n*B*K0*G+3n*BigInt(h)*L*G+L*K0;
  const base={g,k,r,t,packetToCapacity:ratio(B,L),locality:t/k,entropyUpper:h/k,rateUpper:ratio(num,den),refined,loadBalanced,extraBits,extraDegree};
  if(num>=den)return {...base,status:"rate-not-certified-below-one"};
  const K=G**BigInt(u),C0=padding(K,L,refined,loadBalanced);
  // Standard radix order has slack K; balanced shear has slack <=1.
  const clusterSlack=refined||loadBalanced?1n:K;
  const offset=ceilDiv(2n*B*C0,L)+clusterSlack+BigInt(ceilLog2(BigInt(u)*G));
  const margin=den-num;
  let e=Math.max(1,ceilLog2(C0));
  // For n in [2^(e+j),2^(e+j+1)), log2(3n+1)<=e+j+3,
  // log2(n+2)<=e+j+2. Strict inequality at j=0 persists by doubling.
  while(margin*(1n<<BigInt(e))<=den*(offset+BigInt(e+3)+BigInt(extraBits)+BigInt(extraDegree)*BigInt(e+2)))e++;
  return {...base,status:"certified-enumeration-envelope",log2AddressSpace:log2(K),log2BlockCapacity:log2(L),log2PlacementThreshold:log2(C0),dyadicThresholdExponent:e,log10SufficientInput:e*Math.LOG10E*Math.LN2,marginLower:ratio(margin,den)};
}

function sweep(){
  // Selected k,t grid from an approximate rate scan; not a global optimization.
  const grid=[[4096,261],[5120,295],[6144,326],[7168,356],[8192,383],[9216,408],[10240,433],[11264,456],[12288,479],[13312,500],[14336,521],[15360,541],[16384,561],[20480,634],[24576,700],[32768,819],[7086,353],[7087,353],[6761,345],[7090,352],[6762,345],[7091,352],[6763,345],[7092,354]];
  let rows=[];
  for(const [k,t] of grid){
    const p=retrieval(k,t);
    let first=null;
    for(let g=2;g<=64;g++){
      const den=p.L*BigInt(k)*BigInt(g),num=6n*p.B*BigInt(k)*BigInt(g)+3n*BigInt(p.h)*p.L*BigInt(g)+p.L*BigInt(k);
      if(num<den){first=g;break;}
    }
    if(first===null){rows.push({k,t,status:"no certified g <=64"});continue;}
    for(let g=first;g<=Math.min(64,first+2);g++){
      const standard=certificate(p,g),refined=certificate(p,g,{refined:true});
      const loadBalanced=certificate(p,g,{loadBalanced:true});
      rows.push({k,t,g,standard,refined,loadBalanced});
    }
  }
  return rows;
}

function selfTestCrossover(){
  const assert=(x,m)=>{if(!x)throw Error(m);};
  for(let a=1;a<=100;a++)for(let b=1;b<=a;b++) {
    const j=ceilLogRatio(BigInt(a),BigInt(b));
    assert(BigInt(a)<=BigInt(b)<<BigInt(j),"log upper");
    assert(j===0||BigInt(a)>BigInt(b)<<BigInt(j-1),"log minimal");
  }
  for(let k=1;k<=12;k++)for(let t=0;t<=Math.floor(k/2)&&t<k;t++){
    let p=retrieval(k,t),H=0;
    if(t)H=-(t/k)*Math.log2(t/k)-(1-t/k)*Math.log2(1-t/k);
    assert(p.h/k+1e-12>=H,"entropy bound");
    assert(p.h/k-H<1/k+1e-12,"entropy rounding");
  }
  for(let K=1;K<=8;K++){
    let w=0;
    for(let d=1;d<=3;d++){
      function visit(start,rest,weight){if(!rest){w+=weight;return;}for(let v=start;v<K;v++)visit(v,rest-1,weight+(v===0?1:0));}
      visit(0,d,0);
    }
    assert(BigInt(w)===1n+BigInt(K+1)+BigInt((K+1)*(K+2)/2),"weighted types");
  }
  // Check exact threshold inequality and growth on a representative configuration.
  const p=retrieval(8192,383),c=certificate(p,8,{refined:true,extraBits:100,extraDegree:100});
  assert(c.status==="certified-enumeration-envelope","certificate exists");
  const G=8n,K=G**16384n,C0=padding(K,p.L,true),den=p.L*8192n*G,num=6n*p.B*8192n*G+3n*BigInt(p.h)*p.L*G+p.L*8192n;
  const offset=ceilDiv(2n*p.B*C0,p.L)+1n+BigInt(ceilLog2(16384n*G));
  for(let j=0;j<=10;j++)assert((den-num)*(1n<<BigInt(c.dyadicThresholdExponent+j))>den*(offset+BigInt(c.dyadicThresholdExponent+j+3+100)+100n*BigInt(c.dyadicThresholdExponent+j+2)),"dyadic certificate");
  const direct=certificate(p,8,{loadBalanced:true,extraBits:100,extraDegree:100});
  const directC=padding(K,p.L,false,true),directOffset=ceilDiv(2n*p.B*directC,p.L)+1n+BigInt(ceilLog2(16384n*G));
  for(let j=0;j<=10;j++)assert((den-num)*(1n<<BigInt(direct.dyadicThresholdExponent+j))>den*(directOffset+BigInt(direct.dyadicThresholdExponent+j+3+100)+100n*BigInt(direct.dyadicThresholdExponent+j+2)),"direct dyadic certificate");
  assert(direct.dyadicThresholdExponent<c.dyadicThresholdExponent,"direct placement improvement");
  return "passed integer-log minimality, entropy rounding, weighted-type counts, and dyadic inequality checks";
}
export {retrieval,certificate,sweep,selfTestCrossover};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2);
 if(args[0]==="--test")console.log(selfTestCrossover());
 else if(args[0]==="--sweep")console.log(JSON.stringify(sweep(),null,2));
 else{
  const [k,t,g,c=0,d=0]=args.map(Number);
  const p=retrieval(k,t);
  console.log(JSON.stringify([certificate(p,g,{extraBits:c,extraDegree:d}),certificate(p,g,{refined:true,extraBits:c,extraDegree:d}),certificate(p,g,{loadBalanced:true,extraBits:c,extraDegree:d})],null,2));
 }
}
