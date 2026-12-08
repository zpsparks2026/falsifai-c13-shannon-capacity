"""Independent direct-set C13 physical class/atom reconstruction.
Uses the pinned public Lean source data from K012 artifact and exact S012/S020
fixture bytes. No imports from native validators or optimization code.
"""
import collections as c, functools as ft,itertools as it,math,re,json,hashlib,time
from pathlib import Path
root=Path('/tmp/k012/c13-inputs'); bp=root/'c13/data/bpz'
sha=lambda x:hashlib.sha256(x).hexdigest()
enc=lambda x:json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode('ascii')
parent_raw=b'''{"M":"2297157785254208594179200174187456143982600413059440212950763407456629362754061104531763214303416990111178451743425606875238297751356979053077254748357462486952436270058197780792946753524643152139329500824237229021421112721392883918250635092522643788444501866293232680030438418910245507283989140695371377960732077809589307118590489424004996462687952433811849564992686515724017448837362384709215591116212365665192902656","dimension":522,"moves":[0,0,0,0,0,3,0,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0],"ops":{"n1":[[5,2,0,-1]],"n10":[[5,2,0,-1]],"n12":[[5,2,0,-1],[0,1,1,-1]],"n16":[[0,1,1,-1],[2,5,0,-1]],"n17":[[2,5,0,-1]],"n20":[[5,2,0,-1]],"n22":[[5,2,0,-1]],"n36":[[0,1,1,-1],[2,5,0,-1]],"n37":[[2,5,0,-1]],"n38":[[5,2,0,-1]]},"rules":["S3c","S3c","S2b","S2b","S2b","S2b","S3c","S3c","S3c","S2b","S2b","S3c","S3c","S3c","S2b","S3c","S3c","S3c","S3c","S2b","S2b","S3c","S3c","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S3c","S3c","S3c","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b","S2b"],"schema":"c13-native-copy-move.v1","source_commit":"a710d89afaf32cf1dd85c3b0c7cff556f1f49afb","terminal_moves":[3,3,3],"tighten":true}'''
seed_raw=b'''{"M":"2297158283218510436945855108085643906246176154186217419345128972722200061327799501036714433795149679286497589448245478695946736920604611689138302497313400761442440727262054917549262727032595006021979273238289963604596226707343544763185346231979409019113303519739702726423070850251264328780381547530143098605577383767696578227748810514067266492555515410786473950129624157651721047463813162030861326300721624619895750656","dimension":522,"extra_ops":{"n12":[[6,0,0,-1]],"n13":[[5,2,0,-1]],"n16":[[6,0,0,-1]],"n18":[[5,2,0,-1]],"n36":[[6,0,0,-1]],"n8":[[5,2,0,-1]],"terminal0":[[5,6,1,-1],[0,2,1,-1]]},"parent_sha256":"b447a476585fab6d632ea9e1ce84b1c49c1e645f408a94186c9d986d0feaef70","schema":"c13-s020-class-refinement.v1","sites":["n0","n1","n10","n11","n12","n13","n14","n15","n16","n17","n18","n19","n2","n20","n21","n22","n23","n24","n25","n26","n27","n28","n29","n3","n30","n31","n32","n33","n34","n35","n36","n37","n38","n39","n4","n40","n41","n42","n43","n44","n45","n46","n47","n48","n5","n6","n7","n8","n9","terminal0","terminal1","terminal2"]}'''
parent_raw+=b"\n"
assert sha(parent_raw)=='b447a476585fab6d632ea9e1ce84b1c49c1e645f408a94186c9d986d0feaef70',(len(parent_raw),sha(parent_raw))
seed_raw+=b"\n"
assert sha(seed_raw)=='2234cc43c173a33f2efe0f1e65856b371f2a4754e479a0dcc211deb501f5e269',(len(seed_raw),sha(seed_raw))
parent=json.loads(parent_raw);seed=json.loads(seed_raw);assert seed['parent_sha256']==sha(parent_raw)
LAB='BNADOHV';B,N,A,D,O,H,V=range(7);P={O,H,V};sig=(B,N,D,A,O,V,H)
sep_source=(root/'PortRealisation.lean').read_text().split('def sep : Letter → Letter → Bool')[1].split('| _, _ => false')[0]
sep={(LAB.index(a),LAB.index(b)) for a,b in re.findall(r'\b([BNADOHV]), ([BNADOHV]) => true',sep_source)};assert len(sep)==22 and all((b,a) in sep and a!=b for a,b in sep)
allowed=[set(range(7))-{j for j in range(7) if (i,j) in sep} for i in range(7)]
mask=lambda xs:sum(1<<x for x in set(xs));unmask=lambda f:{i for i in range(7) if f>>i&1}
source=(bp/'BaseC13Data.lean').read_text();rawsets=[set(int(v) for v in re.search(r'def '+n+r' : List Nat := \[([0-9,\s]+)\]',source)[1].split(',') if v.strip()) for n in ('Sraw','SXraw','SPraw','SAraw')]
assert list(map(len,rawsets))==[370,370,6,6]
def decode(v):return tuple(v//13**k%13 for k in (3,2,1,0))
# Exact kernel quotient: all 729 physical coordinate-confusability offsets.
shifts=c.Counter(((b-2*a)%13,(d-11*cc)%13,e%13,(f-a)%13) for a,b,cc,d,e,f in it.product((-1,0,1),repeat=6));assert shifts[(0,0,0,0)]==1 and sum(shifts.values())==729
I,X,U,W=map(lambda x:set(map(decode,x)),rawsets)
def hit(x,y):return tuple((a-b)%13 for a,b in zip(x,y)) in shifts
Aset={x for x in X if any(hit(x,y) for y in W)};Dset={x for x in X if any(hit(x,y) for y in U)};assert not Aset&Dset
F=[I-U,X-Aset-Dset,Aset,Dset,U,U,W];assert [len(f)*169 for f in F]==[61516,60502,1014,1014,1014,1014,1014]
Memb=[(i,x) for i,f in enumerate(F) for x in sorted(f)];L=len(Memb);paircnt=0;adj=[set() for _ in Memb]
for j,(b,y) in enumerate(Memb):
 for i,(a,x) in enumerate(Memb):
  hitxy=hit(x,y);paircnt+=1
  if hitxy:adj[i].add(j)
  if a==b:assert hitxy==(i==j)
  if (a,b) in sep:assert not hitxy
C=tuple((a,mask(Memb[j][0] for j in adj[i]),169) for i,(a,x) in enumerate(Memb));R=tuple(frozenset(v) for v in adj)
stats=c.Counter()
def regroup(z,refine=False,prune=False,G=None):
 C,R=z;groups=c.defaultdict(list);stats['premerge_states']+=1
 for i,(a,f,n) in enumerate(C):
  assert n>0 and i in R[i]
  actual={C[j][0] for j in R[i]}
  if not refine:assert actual<=unmask(f)
  for j in range(i):
   stats['premerge_pairs']+=1;b=C[j][0];assert (j in R[i])==(i in R[j]);assert not(j in R[i] and (a==b or (a,b) in sep))
  ff=actual if refine else unmask(f)
  if prune:ff=ff&allowed[a]
  groups[(a,mask(ff))].append(i)
 keys=sorted(groups);idx={i:k for k,key in enumerate(keys) for i in groups[key]}
 C2=tuple((a,f,sum(C[i][2] for i in groups[a,f])) for a,f in keys)
 R2=tuple(frozenset(idx[j] for i in groups[key] for j in R[i]) for key in keys)
 Z=(C2,R2)
 if G is None:return Z,None
 NG=tuple(tuple(sorted(a for k in groups[key] for a in G[k])) for key in keys)
 assert all(len(g)==len(set(g)) for g in NG)
 return Z,NG
base,baseG=regroup((C,R),G=tuple((i,) for i in range(len(C))))
def zenc(z):return (z[0],tuple(mask(r) for r in z[1]))
def orient(z):return regroup((tuple((sig[a],mask(sig[j] for j in unmask(f)),n) for a,f,n in z[0]),z[1]))[0]
def tabwords(s):return tuple(tuple(LAB.index(a.strip().lstrip('.')) for a in w.split(',')) for w in re.findall(r'!\[([^\]]+)\]',s))
tables={}
for m in re.finditer(r'def (T\d[a-z]) : Letter → Finset \(Fin (\d) → Letter\)(.*?)\n\n',(bp/'Substitutions.lean').read_text(),re.S):
 rows={x[1]:tabwords(x[2]) for x in re.finditer(r'\|\s*\.?([BNADOHV])\s*=>(.*?)(?=\|\s*\.?[BNADOHV]\s*=>|$)',m[3],re.S)};tables['S'+m[1][1:]]=tuple(rows[l] for l in LAB)
terms={m[1]:tabwords(m[2]) for m in re.finditer(r'def (C\d[a-z]) : Finset \(Fin \d → Letter\) :=(.*?)\n\n',(bp/'TerminalCodes.lean').read_text(),re.S)}
checks=0
for rows in tables.values():
 for i,row in enumerate(rows):
  assert len(set(row))==len(row)
  pairs=list(it.combinations(row,2))+[(a,b) for j in range(i) if (i,j) in sep for a,b in it.product(row,rows[j])]
  for a,b in pairs:assert any((x,y) in sep for x,y in zip(a,b));checks+=1
for row in terms.values():
 for a,b in it.combinations(row,2):assert any((x,y) in sep for x,y in zip(a,b));checks+=1
nodes=[(m[1],m[2],tuple(a.strip() for a in m[3].split(','))) for m in re.finditer(r'^\s*(n\d+) = (S\d[a-z])\(([^)]+)\)\s*$',(root/'c13/data/long/CertC13b.lean').read_text(),re.M)]
assert len(nodes)==49;dims={'R1':6,'Rf':6}
for k,r,ch in nodes:dims[k]=sum(dims[x] for x in ch)
assert sum(dims[k] for k in ['n17','n37','n48'])==522
# Direct product-class geometry, without native bitset composition.
LASTKEYS=[None]
def raw_compose(rows,ds):
 keys=[];C=[]
 for a,row in enumerate(rows):
  for word in row:
   for ix in it.product(*(tuple(i for i,(l,f,n) in enumerate(d[0]) if l==x) for d,x in zip(ds,word))):
    cc=[d[0][i] for d,i in zip(ds,ix)];flags=[unmask(f) for _,f,_ in cc];f=mask(j for j,row2 in enumerate(rows) if any(all(a in v for a,v in zip(w,flags)) for w in row2));C.append((a,f,math.prod(n for _,_,n in cc)));keys.append(ix)
 R=tuple(frozenset(j for j,y in enumerate(keys) if all(b in d[1][a] for d,a,b in zip(ds,x,y))) for x in keys)
 stats['raw_product_pair_checks']+=len(keys)**2
 LASTKEYS[0]=tuple(keys)
 return tuple(C),R

def transform(z,entries,refine,G=None):
 C,R=z;return regroup((tuple((a,f,C[k][2]) for k,a,f in entries),tuple(frozenset(j for j,(l,_,_) in enumerate(entries) if l in R[k]) for k,_,_ in entries)),refine,G=None if G is None else tuple(G[k] for k,_,_ in entries))
def move(z,m,tighten,refine,G=None):
 if tighten:z,G=regroup(z,refine,True,G)
 if not m:return z,G
 C,R=z;selected={i for i in (A,D) if m>>(i-A)&1};affected={i for i,f,n in C if i in selected and not unmask(f)&P}
 entries=[(k,N if i in selected and not unmask(f)&P else i,mask(unmask(f)|({N} if unmask(f)&affected else set()))) for k,(i,f,n) in enumerate(C)]
 z,G=transform(z,entries,refine,G)
 return regroup(z,refine,True,G) if tighten else (z,G)
def edit(z,op,refine,required=False,G=None):
 s,t,cp,sel=op;z,G=regroup(z,refine,True,G);C,R=z
 avoid={t}|{j for j in range(7) if (t,j) in sep}
 if not cp:avoid.discard(s)
 entries=[];active_n=0
 for k,(i,f,n) in enumerate(C):
  fset=unmask(f);active=i==s and not fset&avoid and (sel==-1 or f==sel);nf=fset|({t} if s in fset else set())
  if not active or cp:entries.append((k,i,mask(nf&allowed[i])))
  if active:entries.append((k,t,mask((nf|{t})&allowed[t])));active_n+=n
 if not active_n:assert not required;return z,G
 return transform(z,entries,refine,G)
ss=set(seed['sites']);ex=seed['extra_ops'];state={'R1':(base,baseG),'Rf':regroup((tuple((sig[a],mask(sig[j] for j in unmask(f)),n) for a,f,n in base[0]),base[1]),G=baseG)}
def edits(z,k,ref,G=None):
 for op in parent['ops'].get(k,[]):z,G=edit(z,op,ref,G=G)
 for op in ex.get(k,[]):z,G=edit(z,op,True,True,G=G)
 return z,G
for k in list(state):state[k]=edits(state[k][0],k,False,G=state[k][1])
STATE={};KEYS={};STATE['R1'],STATE['Rf']=state['R1'],state['Rf'];state={k:v[0] for k,v in state.items()}
terminal_nodes=('n17','n37','n48'); provenance={}
for i,(k,r,ch) in enumerate(nodes):
 ref=k in ss;raw=raw_compose(tables[parent['rules'][i]],tuple(state[x] for x in ch));KEYS[k]=LASTKEYS[0]
 G=tuple((a,) for a in range(len(raw[0])))
 v,G=regroup(raw,ref,G=G);v,G=move(v,parent['moves'][i],parent['tighten'],ref,G);state[k],G=edits(v,k,ref,G)
 STATE[k]=(state[k],G)
 if k in terminal_nodes:provenance[k]=(raw,G)
 if i%10==0:print('node',i,k,len(state[k][0]),flush=True)
Z=[];maps=[]
for i,k in enumerate(terminal_nodes):
 t='terminal'+str(i);ref=t in ss;raw,G=provenance[k];z,G=move(state[k],parent['terminal_moves'][i],parent['tighten'],ref,G);z,G=edits(z,t,ref,G);state[t]=z
 C,R=raw
 fine=tuple((g,a) for g,v in enumerate(G) for a in v)
 FC=tuple((g,0,C[a][2]) for g,a in fine)
 FR=tuple(frozenset(j for j,(_,b) in enumerate(fine) if b in R[a]) for g,a in fine)
 for g,gg in enumerate(G):
  assert sum(C[a][2] for a in gg)==z[0][g][2]
  for a,b in it.combinations(gg,2):assert b not in R[a];stats['atom_disjoint_pairs']+=1
  for h,hh in enumerate(G):assert (h in z[1][g])==any(b in R[a] for a in gg for b in hh);stats['atom_projection_class_pairs']+=1
 Z.append((FC,FR));maps.append(fine)
 print(t,'raw',len(C),'fine',len(FC),'coarse',len(G),flush=True)
atom_raw=enc({'F1':zenc(Z[1]),'map1':maps[1]});print('atom sha',sha(atom_raw))
import pickle;pickle.dump(dict(Z=Z,maps=maps,STATE=STATE,KEYS=KEYS,nodes=nodes,Memb=Memb,dims=dims,sep=sep),open('prov.pkl','wb'))
