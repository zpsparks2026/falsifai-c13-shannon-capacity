import pickle, json, hashlib, itertools as it, collections as c, zlib, math, os
CERT = os.environ.get('CERT', 'K016')
d = pickle.load(open('prov.pkl', 'rb')); Z = list(d['Z']); maps = d['maps']
sha = lambda x: hashlib.sha256(x).hexdigest()
enc = lambda x: json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('ascii')
mask = lambda xs: sum(1 << x for x in set(xs))
zenc = lambda z: (z[0], tuple(mask(r) for r in z[1]))
G = {0: [[0,1,2,4,5,6,7,8,9,10,11,12,13],[3]],
 1: [[14,15,16,17,18,19,20,21,22,24,26,28,30,33,36,38,39,45,46,47,48,49,50,51,52,53,54,55,56,58,61],[40,42],[23,25,27,29,31,32,41,44,57,59,60],[63],[34,37],[35,43],[62,64,65,66,67]],
 2: [[68,71],[69],[70,72,73,74]],
 3: [[75,76,77],[78,81],[79,83,91,94,95,103,106,107,118,119,122,123],[82,88,90],[80],[92,98,104,112,120],[84,86],[85,87,97,100,101,110,111,114,115],[89,93,102,105,116,117,121],[96,99,108,109,113]],
 4: [[124,125,126,127,128,129,134,135,136,137,138,144,145,146,147,148,149,150,151,152,153,154,156,157,158,159,160,161,162],[130,131,132,133,139,140,141,142,143],[155]],
 5: [[163,164,167,168],[181,189],[171,172,173],[165,166],[174,175,176,177,178,179,180],[169,190],[188],[170],[182,183,185,187],[186],[184]],
 8: [[205],[206,207,208],[209,210,211,212],[213],[214,215,216]]}
if CERT in ('K017', 'K018', 'K019', 'K020', 'K021'):  # K017 NEW_GROUPS (c13_k017_multisplit_lns_native.py)
    G[2] = [[68],[71],[69],[70,72,73,74]]
    G[3] = [[75,77],[76],[78,81],[79,83],[91,94,95,103,106,107,118,119,122,123],[82,88,90],[80],[92,98,104,112,120],[84,86],[85,87,97,100,101,110,111,114,115],[89,93,102,105,116,117,121],[96,99,108,109,113]]
if CERT in ('K020', 'K021'):  # K020 NEW_GROUPS (K020/c13_k020_split_collapsed_native.py): classes 1 and 8; K021 keeps the K020 state
    G[1] = [[14,15,16,17,18,19,20,21,22,24,26,28,30,33,36,38,39,45,46,47,48,49,50,51,52,53,54,55,56,58,61],[40,42],[23,25,27,29,31,32,41,44,57,59,60],[63],[34],[37],[35,43],[62,64,65,66,67]]
    G[8] = [[205],[206,207,208],[209],[210,211,212],[213],[214],[215,216]]
EXPECT = {'K016': 'e998d2a113c7c9e8f99a009f893817a482cc37b73ede3b728b32de93f093edc6', 'K019': 'c33d0f33b29594b0d22045b935aeff0e0501dbf1e1dcc7fba939cffd76e6d944', 'K020': 'df2bed808e3f28d2b580ff34eaaca32eeff58d8d4db745e4129d1358e4fc81d2', 'K021': 'df2bed808e3f28d2b580ff34eaaca32eeff58d8d4db745e4129d1358e4fc81d2'}[CERT]
by = c.defaultdict(list)
for i, (g, a) in enumerate(maps[1]): by[g].append(i)
parts = []
for g, aa in sorted(by.items()):
    pp = [[i] for i in aa] if g in [6, 7, 9, 10] else G.get(g, [aa]); assert sorted(it.chain.from_iterable(pp)) == aa
    for p in pp: parts.append((g, p))
C, R = Z[1]
for g, p in parts:
    for a, b in it.combinations(p, 2): assert b not in R[a]
CC = tuple((g, 0, sum(C[a][2] for a in p)) for g, p in parts)
RR = tuple(frozenset(j for j, (_, q) in enumerate(parts) if any(b in R[a] for a in p for b in q)) for g, p in parts)
Z[1] = (CC, RR); raw = enc(tuple(zenc(v) for v in Z)); print(CERT, 'state', sha(raw), [len(v[0]) for v in Z])
assert sha(raw) == EXPECT
assert zlib.decompress(open('class-state.json.zlib','rb').read()) == raw
cand = json.load(open('frozen-candidate.json')); assert cand['class_state_sha256'] == sha(raw)
W = [tuple(w) for w in cand['words']]
M = sum(math.prod(Z[i][0][a][2] for i, a in enumerate(w)) for w in W); assert M == int(cand['M']); print('M ok', len(W))
pickle.dump(dict(Z=Z, parts=parts, maps=maps), open('k016.pkl', 'wb'))
