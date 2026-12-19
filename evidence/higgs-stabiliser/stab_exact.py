"""Exact stabiliser of the A2 Higgs pairing patterns in gl(5).

Data copied from src/A2Assembly.lean (states, source, sector, sign, forward, reverse).
Each elementary matrix E[a,b] (e_b -> e_a) acts on the wedge states as a derivation;
for X = sum x_ab E[a,b], the condition rowLift(L X) P + P (L X)^T = 0 is linear in x.
We solve it exactly over the rationals (SymPy) for all eight patterns jointly.
Expected: the solution space is {A (+) 0 (+) (-tr A) : A in gl(3)}, dimension 9.
"""
import sympy as sp

states = [{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4},
          {0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}]
source = [11,8,6,14,4,3,13,1,12,0,10,9,0,7,5,2]
sector = [0,1,1,2,1,1,2,1,2,1,3,3,0,2,2,2]
def sgn(t): return 1 if t in (2,3,7,8,11,14) else -1
def reverse(t): return source[t] + 1
def forward(t):
    if t in (0,12): return True
    if sector[t] == 1: return 4 in states[source[t]]
    return source[t] < t - 1

def pattern(s, fw):
    M = sp.zeros(16, 15)
    for t in range(16):
        if t != 12 and sector[t] == s and forward(t) == fw:
            M[t, source[t]] = sgn(t) if fw else sgn(reverse(t))
    return M

def between(S, a, b):
    return sum(1 for c in S if (a < c < b) or (b < c < a))

def dE(a, b):
    D = sp.zeros(15, 15)
    for k, S in enumerate(states):
        if b in S and (a == b or a not in S):
            new = (S - {b}) | {a}
            D[states.index(new), k] = (-1) ** between(S, a, b)
    return D

xs = sp.symbols('x0:25')
L = sp.zeros(15, 15)
for a in range(5):
    for b in range(5):
        L += xs[5*a + b] * dE(a, b)
R = sp.zeros(16, 16); R[1:, 1:] = L
eqs = []
for s in range(4):
    for fw in (True, False):
        P = pattern(s, fw)
        if P.is_zero_matrix: continue
        eqs += [e for e in (R*P + P*L.T) if e != 0]
A, _ = sp.linear_eq_to_matrix(eqs, xs)
ns = A.nullspace()
print('stabiliser dimension', len(ns))
target = []
for a in range(3):
    for b in range(3):
        X = sp.zeros(5, 5); X[a, b] = 1
        if a == b: X[4, 4] = -1
        target.append(list(X))
T = sp.Matrix(target).T
N = sp.Matrix.hstack(*ns)
print('span equals {A + 0 + (-tr A)}:', T.rank() == 9 and sp.Matrix.hstack(T, N).rank() == 9)
