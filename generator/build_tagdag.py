"""Build the tagged DAG for the C13 K016 certificate from the provenance reconstruction and
check, in plain Python, every obligation the Lean proof will check.
Tags: base R1/Rf classes (syndrome lists), node classes n0..n48 (rows over child classes),
terminal T0/T1/T2 classes (rows over children of n17/n37/n48), final code words."""
import pickle, json, math, itertools as it, hashlib, collections as c

P = pickle.load(open('prov.pkl', 'rb')); K = pickle.load(open('k016.pkl', 'rb'))
STATE, KEYS, nodes, Memb, dims = P['STATE'], P['KEYS'], P['nodes'], P['Memb'], P['dims']
cand = json.load(open('frozen-candidate.json'))
enc4 = lambda x: ((x[0] * 13 + x[1]) * 13 + x[2]) * 13 + x[3]

G = {}  # node -> dict(children, tags=[{rows or syn, mass}], rel=[set])
for b in ('R1', 'Rf'):
    (C, R), Gr = STATE[b]
    tags = [dict(syn=sorted(enc4(Memb[i][1]) for i in g), mass=C[j][2]) for j, g in enumerate(Gr)]
    for t in tags: assert t['mass'] == 169 * len(t['syn']) and len(set(t['syn'])) == len(t['syn'])
    G[b] = dict(children=[], dim=6, tags=tags, rel=[sorted(r) for r in R])
for k, r, ch in nodes:
    (C, R), Gr = STATE[k]; keys = KEYS[k]
    tags = [dict(rows=[list(keys[a]) for a in g], mass=C[j][2]) for j, g in enumerate(Gr)]
    G[k] = dict(children=list(ch), dim=dims[k], tags=tags, rel=[sorted(x) for x in R])
# terminal coordinates
Z, parts, maps = K['Z'], K['parts'], K['maps']
term_nodes = ('n17', 'n37', 'n48'); chmap = {k: ch for k, r, ch in nodes}
# raw keys of terminal nodes = KEYS[k] (raw classes); fine items (g, a)
for j, k in enumerate(term_nodes):
    C, R = Z[j]
    if j == 1:
        tags = [dict(rows=[list(KEYS[k][maps[1][i][1]]) for i in p], mass=C[q][2]) for q, (g, p) in enumerate(parts)]
    else:
        tags = [dict(rows=[list(KEYS[k][a])], mass=C[q][2]) for q, (g, a) in enumerate(maps[j])]
    G['T%d' % j] = dict(children=list(chmap[k]), dim=dims[k], tags=tags, rel=[sorted(x) for x in R])
order = ['R1', 'Rf'] + [k for k, r, ch in nodes] + ['T0', 'T1', 'T2']

# ---- independent Python checks of every obligation ----
mass = {}
for k in order:
    g = G[k]; rel = [set(x) for x in g['rel']]
    n = len(g['tags'])
    for a in range(n):
        assert a in rel[a]
        for b in rel[a]: assert a in rel[b]
    if not g['children']:
        mass[k] = [t['mass'] for t in g['tags']]; continue
    ch = g['children']; crel = [[set(x) for x in G[x]['rel']] for x in ch]
    sep = lambda i, x, y: y not in crel[i][x]
    apart = lambda u, v: any(sep(i, x, y) for i, (x, y) in enumerate(zip(u, v)))
    W = []
    for a, t in enumerate(g['tags']):
        rows = [tuple(r) for r in t['rows']]; assert len(set(rows)) == len(rows)
        for u, v in it.combinations(rows, 2): assert apart(u, v), (k, a)
        w = sum(math.prod(mass[ch[i]][x] for i, x in enumerate(r)) for r in rows); assert w == t['mass'], (k, a)
        W.append(w)
    for a, b in it.combinations(range(n), 2):
        if b not in rel[a]:
            for u in g['tags'][a]['rows']:
                for v in g['tags'][b]['rows']: assert apart(u, v), (k, a, b)
    mass[k] = W
assert sum(G[k]['dim'] for k in ('T0', 'T1', 'T2')) == 522
words = [tuple(w) for w in cand['words']]
M = sum(math.prod(mass['T%d' % i][x] for i, x in enumerate(w)) for w in words); assert M == int(cand['M'])
print('python obligations ok; tags', sum(len(G[k]['tags']) for k in order), 'M ok')
json.dump(dict(order=order, nodes=G, words=[list(w) for w in words], M=cand['M']), open('tagdag.json', 'w'))
