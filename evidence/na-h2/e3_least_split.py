"""NA-H2 E3: least split carrier.

For each n and each cycle type, the lasting sector L = range(T), T = A - A^T with A the relabelling
(sigma x sigma) on R^(n x n), and the joint closure directions K = {row sums = column sums = 0}
(ToE NativeComplex.joint_unitary). Reports the complex dimension of L, the real dimension of L ∩ K,
whether L ∩ K is T-invariant, and whether L splits into two nonzero blocks.
"""
import numpy as np, itertools as it
from scipy.linalg import null_space, orth

def analyse(n, s):
    N = n * n; idx = lambda i, j: i * n + j
    A = np.zeros((N, N))
    for i in range(n):
        for j in range(n): A[idx(s[i], s[j]), idx(i, j)] = 1
    T = A - A.T
    L = orth(T)
    C = []
    for i in range(n):
        r = np.zeros(N); c = np.zeros(N)
        for j in range(n): r[idx(i, j)] = 1; c[idx(j, i)] = 1
        C += [r, c]
    K = null_space(np.array(C))
    ns = null_space(np.hstack([L, -K]))
    LK = L @ ns[:L.shape[1]] if ns.size else np.zeros((N, 0))
    dLK = np.linalg.matrix_rank(LK) if LK.size else 0
    inv = dLK == 0 or np.linalg.matrix_rank(np.hstack([LK, T @ LK])) == dLK
    return L.shape[1] // 2, dLK, inv

for n in range(2, 6):
    seen = set()
    for p in it.permutations(range(n)):
        ct = []; vis = set()
        for i in range(n):
            if i in vis: continue
            c = 0; j = i
            while j not in vis: vis.add(j); j = p[j]; c += 1
            ct.append(c)
        ct = tuple(sorted(ct, reverse=True))
        if ct in seen: continue
        seen.add(ct)
        cL, dLK, inv = analyse(n, p)
        if cL:
            split = inv and 0 < dLK < 2 * cL
            print(n, ct, 'lasting_complex_dim=%d' % cL, 'LK_real_dim=%d' % dLK, 'T_invariant=%s' % inv,
                  'split=%s' % split, 'blocks=(%d,%d)' % (dLK // 2, cL - dLK // 2) if split else '')
