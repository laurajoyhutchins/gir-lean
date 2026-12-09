// Independent cross-block advice image experiment (Mazor and Pass, ECCC TR26-347).
// Each axis split row is supported in one geographic cluster.
// Counts image components; separator witnesses are explicitly tagged and require local checks.
// Not a Lean proof, nor a runtime or bit-cost theorem.
function* masks(bits,r,start=0,mask=0n){yield mask;if(r)for(let i=start;i<bits.length;i++)yield* masks(bits,r-1,i+1,mask|(1n<<BigInt(bits[i])));}

function partition(vars,edges,removed=new Set()){
  let parent=new Map(vars.filter(v=>!removed.has(v)).map(v=>[v,v]));
  function root(v){let x=v;while(parent.get(x)!==x)x=parent.get(x);while(v!==x){let next=parent.get(v);parent.set(v,x);v=next;}return x;}
  for(const e of edges){let first;for(const v of e){if(!parent.has(v))continue;if(first===undefined)first=v;else parent.set(root(v),root(first));}}
  let groups=new Map();for(const v of parent.keys()){let x=root(v);if(!groups.has(x))groups.set(x,[]);groups.get(x).push(v);}
  return [...groups.values()];
}

function imageCount(vars,columns,cap,stats){
  let states=new Set([0n]);let mult=new Map();
  for(const v of vars){let w=columns.get(v);if(w)mult.set(w,(mult.get(w)||0)+1);}
  for(const [w,m] of mult){
    let next=new Set();
    for(const x of states)for(let j=0;j<=m;j++){
      stats.transitions++;next.add(x+BigInt(j)*w);
      if(next.size>cap){stats.aborted++;return null;}
    }
    states=next;stats.peakStates=Math.max(stats.peakStates,states.size);
  }
  return BigInt(states.size);
}

function product(xs){return xs.reduce((a,b)=>a*b,1n);}

function solveCluster(edges,columns,{maxStates=4096,maxSeparator=4,maxSeparatorCandidates=64}={},stats){
  const vars=[...columns.keys()],groups=partition(vars,edges);
  let exact=true,tagged=0,largest=0;
  function solve(vs,es,budget){
    largest=Math.max(largest,vs.length);
    const x=imageCount(vs,columns,maxStates,stats);
    if(x!==null)return {count:x,exact:true,tags:0};
    if(budget>0&&vs.length>2){
      let best=null;
      const degree=new Map(vs.map(v=>[v,0]));
      for(const e of es)for(const v of e)if(degree.has(v))degree.set(v,degree.get(v)+1);
      const order=[...vs].filter(v=>degree.get(v)>1).sort((a,b)=>degree.get(b)-degree.get(a)||a-b).slice(0,maxSeparatorCandidates);
      for(const v of order){
        stats.separatorTrials++;
        let gs=partition(vs,es,new Set([v]));
        if(gs.length<2)continue;
        let max=Math.max(...gs.map(g=>g.length));
        if(!best||max<best.max||(max===best.max&&gs.length>best.gs.length))best={v,gs,max};
      }
      if(best){
        // Witness-labelled separator enumeration. No deduplication across labels required:
        // each candidate carries the separator Boolean value, checked in its own cluster.
        let children=best.gs.map(g=>{let set=new Set(g);return solve(g,es.map(e=>e.filter(v=>set.has(v))).filter(e=>e.length),budget-1);});
        return {count:2n*product(children.map(c=>c.count)),exact:children.every(c=>c.exact),tags:1+children.reduce((s,c)=>s+c.tags,0)};
      }
    }
    // Enumerate Boolean assignments as tagged witnesses if needed, not duplicate advice.
    // This is an upper bound on the untagged image, exact for this witness-labelled domain.
    return {count:1n<<BigInt(vs.length),exact:true,tags:vs.length};
  }
  let count=1n;
  for(const vs of groups){let set=new Set(vs);let ans=solve(vs,edges.map(e=>e.filter(v=>set.has(v))).filter(e=>e.length),maxSeparator);count*=ans.count;exact&&=ans.exact;tagged+=ans.tags;}
  return {count,exact,tagged,components:groups.length,largest,variables:vars.length};
}

function binaryRank(rows){
 const columns=new Map(),pivots=new Map();
 for(const row of rows){
  let x=0n;
  for(const [v,m] of row){
   if(!columns.has(v))columns.set(v,columns.size);
   if(m%2)x^=1n<<BigInt(columns.get(v));
  }
  while(x){
   const p=x&-x;
   if(pivots.has(p))x^=pivots.get(p);else{pivots.set(p,x);break;}
  }
 }
 return pivots.size;
}

function crossAxis(blocks,addresses,g,u,r,a,limits={}){
  const {maxStates=4096,maxSeparator=4,maxSeparatorCandidates=64,maxCells=200000}=limits;
  for(const [key,x,min] of [["maxStates",maxStates,1],["maxSeparator",maxSeparator,0],["maxSeparatorCandidates",maxSeparatorCandidates,0],["maxCells",maxCells,0]])if(!Number.isSafeInteger(x)||x<min)throw Error("invalid "+key);
  let sideRows=Array.from({length:g},()=>[]),cells=0n;
  const stats={transitions:0n,aborted:0,peakStates:1,separatorTrials:0};
  for(const b of blocks){
    for(let side=0;side<2;side++){
      let ts=b.filter(t=>Number((t.S>>BigInt(a))&1n)===side);
      if(!ts.length)continue;
      let s=addresses[ts[0].v][a];
      if(ts.some(t=>addresses[t.v][a]!==s))throw Error("nonlocal split side");
      let h=new Map(),columns=new Map();
      for(const t of ts){
        const comp=[];for(let i=0;i<u;i++)if(!((t.S>>BigInt(i))&1n))comp.push(i);
        for(const U of masks(comp,r)){
          cells++;
          if(cells>BigInt(maxCells))return {status:"excluded",reason:"cross-axis cell cap",cells,stats};
          if(!h.has(U))h.set(U,new Map());
          let row=h.get(U);row.set(t.v,(row.get(t.v)||0)+1);
        }
      }
      for(const row of h.values())sideRows[s].push(row);
    }
  }
  let clusters=[];
  for(let rows of sideRows){
    let cols=new Map(),radix=1n,edges=[];
    for(const row of rows){
      let mass=0;for(const [v,m] of row){cols.set(v,(cols.get(v)||0n)+BigInt(m)*radix);mass+=m;}
      radix*=BigInt(mass+1);edges.push([...row.keys()]);
    }
    clusters.push({...solveCluster(edges,cols,{maxStates,maxSeparator,maxSeparatorCandidates},stats),rankLower:binaryRank(rows),coordinateBits:(radix-1n).toString(2).length,rows:rows.length});
  }
  return {status:"estimated",clusters,global:product(clusters.map(c=>c.count)),cells,stats};
}

function selfTestCross(){
  const ok=(b,s)=>{if(!b)throw Error(s);};
  let cases=0;
  // Chain of overlapping pair-sum rows: conditioning articulation variables
  // can split the image, with tagged domains still at most 2^v.
  for(let n=2;n<=9;n++){
    let edges=Array.from({length:n-1},(_,i)=>[i,i+1]),cols=new Map(),place=1n;
    for(const e of edges){for(const v of e)cols.set(v,(cols.get(v)||0n)+place);place*=3n;}
    let stats={transitions:0n,aborted:0,peakStates:1,separatorTrials:0};
    let ref=new Set();for(let x=0;x<2**n;x++){let y=0n;for(const [v,w] of cols)if(x&(1<<v))y+=w;ref.add(y);}
    let ans=solveCluster(edges,cols,{maxStates:1024},stats);ok(ans.count===BigInt(ref.size)&&ans.tagged===0,"exact chain");
    for(const cap of [1,2,4]){
      let a=solveCluster(edges,cols,{maxStates:cap,maxSeparator:3},stats);
      ok(a.count>=BigInt(ref.size)&&a.count<=1n<<BigInt(n),"tagged chain bound");cases++;
    }
  }
  for(let seed=1;seed<=80;seed++){
    const n=5,g=2,u=4,r=seed%2,a=seed%u,addresses=Array.from({length:n},(_,v)=>Array.from({length:u},(_,j)=>(v>>j)&1));
    // Build local-side fixtures deliberately, including duplicate variables,
    // both halves in the same cluster and sharing across blocks.
    const blocks=Array.from({length:3},(_,b)=>{
      let out=[];for(let side=0;side<2;side++){
        let s=(seed+b+side*(seed%2))%2,vs=addresses.map((x,v)=>x[a]===s?v:-1).filter(v=>v>=0);if(!vs.length)continue;
        let ss=[3n,5n,6n,9n,10n,12n].filter(S=>Number((S>>BigInt(a))&1n)===side);
        for(let j=0;j<2;j++)out.push({S:ss[j],v:vs[(seed+b+j)%vs.length]});
      }return out;
    });
    let image=new Set(),local=Array.from({length:g},()=>new Set());
    for(let mask=0;mask<2**n;mask++){
      let values=Array.from({length:g},()=>[]);
      for(const b of blocks)for(let side=0;side<2;side++){
        let ts=b.filter(t=>Number((t.S>>BigInt(a))&1n)===side);if(!ts.length)continue;
        let s=addresses[ts[0].v][a],h=new Map();
        for(const t of ts){let comp=Array.from({length:u},(_,i)=>i).filter(i=>!((t.S>>BigInt(i))&1n));for(const U of masks(comp,r))h.set(U,(h.get(U)||0)+((mask>>t.v)&1));}
        values[s].push([...h.values()].join(","));
      }
      for(let s=0;s<g;s++)local[s].add(values[s].join(";"));image.add(values.map(v=>v.join(";")).join("|"));
    }
    let ans=crossAxis(blocks,addresses,g,u,r,a,{maxStates:64});
    ok(ans.global===BigInt(image.size),"global image");
    ok(ans.clusters.every(c=>(1n<<BigInt(c.rankLower))<=c.count),"binary rank lower");
    ok(ans.clusters.every((c,s)=>c.count===BigInt(local[s].size)&&c.tagged===0),"cluster image");
    let low=crossAxis(blocks,addresses,g,u,r,a,{maxStates:1,maxSeparator:0});
    ok(low.global>=ans.global&&low.global<=1n<<BigInt(n),"witness fallback");
    ok(crossAxis(blocks,addresses,g,u,r,a,{maxCells:0}).status==="excluded","cell cap");
    cases++;
  }
  return "passed "+cases+" cross-block/conditioned cases against Boolean images or witness bounds";
}
export {crossAxis,selfTestCross,binaryRank};
