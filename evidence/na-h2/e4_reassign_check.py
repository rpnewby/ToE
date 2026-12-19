"""NA-H2 E4: exhaustive check of the reassignment cost on all 512 records (3 possibilities, 3 marks).

Burden counts as in ToE `EditBurden`: missing possibilities, doubled possibilities, ordered collisions.
Prints, for each weighting (reassign, add, delete), whether the cost is a function of the burden triple,
and whether it vanishes exactly on permutation graphs.
"""
import itertools as it, collections
P = [(a, b) for a in range(3) for b in range(3)]
perms = list(it.permutations(range(3)))
graphs = [frozenset((a, p[a]) for a in range(3)) for p in perms]

def cost(r, wr, wa, wd):
    best = None
    for g in graphs:
        extra, miss = r - g, g - r
        ea = collections.Counter(a for a, _ in extra); ma = collections.Counter(a for a, _ in miss)
        k = sum(min(ea[a], ma[a]) for a in range(3))
        c = k * wr + (len(extra) - k) * wd + (len(miss) - k) * wa
        best = c if best is None else min(best, c)
    return best

def burden(r):
    poss = collections.Counter(a for a, _ in r); marks = collections.Counter(b for _, b in r)
    missing = sum(1 for a in range(3) if poss[a] == 0)
    doubled = sum(1 for a in range(3) if poss[a] >= 2)
    coll = len({(a, b) for a, m in r for b, n in r if a != b and m == n})  # ordered pairs sharing a mark (Lean `collisions`)
    return missing, doubled, coll

for w in [(1, 1, 1), (1, 2, 2), (1.5, 1, 1)]:
    cls = collections.defaultdict(set); zero_ok = True
    for bits in range(512):
        r = frozenset(P[i] for i in range(9) if bits >> i & 1)
        c = cost(r, *w)
        cls[burden(r)].add(c)
        zero_ok &= (c == 0) == (r in graphs)
    split = sorted(k for k, v in cls.items() if len(v) > 1)
    print(w, 'function_of_burden=%s' % (not split), 'split_classes=%s' % split, 'null_separating=%s' % zero_ok)
