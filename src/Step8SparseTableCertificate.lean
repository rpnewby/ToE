/-!
Sparse reflected certificate for the Step 8 Higgs table condition (8 Dec 2026).
No matrices, no sums over Fin 15: the Higgs table is a signed partial permutation, so
Xpad * Q and Q * conj X are each a short list of (row, col, value) entries built from the
sparse generator list.  The condition is equality of the two normalised lists, by kernel `decide`.
Generator entries are copied verbatim from R2NativeGaugeCoordinateFamily.generatorEntries.
-/
namespace Step8SparseTable

structure Ent where
  r : Nat
  c : Nat
  re : Int
  im : Int
deriving DecidableEq, Repr

def gens : List (List Ent) := [
  [⟨1,4,0,1⟩, ⟨2,5,0,1⟩, ⟨3,6,0,1⟩, ⟨4,1,0,1⟩, ⟨5,2,0,1⟩, ⟨6,3,0,1⟩, ⟨13,14,0,1⟩, ⟨14,13,0,1⟩],
  [⟨1,4,1,0⟩, ⟨2,5,1,0⟩, ⟨3,6,1,0⟩, ⟨4,1,-1,0⟩, ⟨5,2,-1,0⟩, ⟨6,3,-1,0⟩, ⟨13,14,1,0⟩, ⟨14,13,-1,0⟩],
  [⟨0,4,0,-1⟩, ⟨2,7,0,1⟩, ⟨3,8,0,1⟩, ⟨4,0,0,-1⟩, ⟨7,2,0,1⟩, ⟨8,3,0,1⟩, ⟨12,14,0,-1⟩, ⟨14,12,0,-1⟩],
  [⟨0,4,-1,0⟩, ⟨2,7,1,0⟩, ⟨3,8,1,0⟩, ⟨4,0,1,0⟩, ⟨7,2,-1,0⟩, ⟨8,3,-1,0⟩, ⟨12,14,-1,0⟩, ⟨14,12,1,0⟩],
  [⟨0,1,0,1⟩, ⟨1,0,0,1⟩, ⟨5,7,0,1⟩, ⟨6,8,0,1⟩, ⟨7,5,0,1⟩, ⟨8,6,0,1⟩, ⟨12,13,0,1⟩, ⟨13,12,0,1⟩],
  [⟨0,1,1,0⟩, ⟨1,0,-1,0⟩, ⟨5,7,1,0⟩, ⟨6,8,1,0⟩, ⟨7,5,-1,0⟩, ⟨8,6,-1,0⟩, ⟨12,13,1,0⟩, ⟨13,12,-1,0⟩],
  [⟨1,1,0,1⟩, ⟨2,2,0,1⟩, ⟨3,3,0,1⟩, ⟨4,4,0,-1⟩, ⟨5,5,0,-1⟩, ⟨6,6,0,-1⟩, ⟨13,13,0,1⟩, ⟨14,14,0,-1⟩],
  [⟨0,0,0,2⟩, ⟨1,1,0,-1⟩, ⟨2,2,0,1⟩, ⟨3,3,0,1⟩, ⟨4,4,0,-1⟩, ⟨5,5,0,1⟩, ⟨6,6,0,1⟩, ⟨7,7,0,-2⟩, ⟨8,8,0,-2⟩, ⟨12,12,0,2⟩, ⟨13,13,0,-1⟩, ⟨14,14,0,-1⟩],
  [⟨2,3,0,1⟩, ⟨3,2,0,1⟩, ⟨5,6,0,1⟩, ⟨6,5,0,1⟩, ⟨7,8,0,1⟩, ⟨8,7,0,1⟩, ⟨10,11,0,1⟩, ⟨11,10,0,1⟩],
  [⟨2,3,1,0⟩, ⟨3,2,-1,0⟩, ⟨5,6,1,0⟩, ⟨6,5,-1,0⟩, ⟨7,8,1,0⟩, ⟨8,7,-1,0⟩, ⟨10,11,1,0⟩, ⟨11,10,-1,0⟩],
  [⟨2,2,0,1⟩, ⟨3,3,0,-1⟩, ⟨5,5,0,1⟩, ⟨6,6,0,-1⟩, ⟨7,7,0,1⟩, ⟨8,8,0,-1⟩, ⟨10,10,0,1⟩, ⟨11,11,0,-1⟩],
  [⟨0,0,0,4⟩, ⟨1,1,0,4⟩, ⟨2,2,0,-1⟩, ⟨3,3,0,-1⟩, ⟨4,4,0,4⟩, ⟨5,5,0,-1⟩, ⟨6,6,0,-1⟩, ⟨7,7,0,-1⟩, ⟨8,8,0,-1⟩, ⟨9,9,0,-6⟩, ⟨10,10,0,3⟩, ⟨11,11,0,3⟩, ⟨12,12,0,-2⟩, ⟨13,13,0,-2⟩, ⟨14,14,0,-2⟩]
]

def source : List Nat := [11,8,6,14,4,3,13,1,12,0,10,9,0,7,5,2]
def sector : List Nat := [0,1,1,2,1,1,2,1,2,1,3,3,0,2,2,2]
def sgn : List Int := [-1,-1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1,1,-1]

/-- signed table entries (row, col, sign) for sector s and orientation o -/
def table (o s : Nat) : List (Nat × Nat × Int) :=
  (List.range 16).filterMap fun t =>
    if t = 12 ∨ sector.getD t 9 ≠ s then none
    else if o = 0 then some (t, source.getD t 0, sgn.getD t 0)
    else if t = 0 then none
    else some (source.getD t 0 + 1, t - 1, sgn.getD t 0)

/-- (Xpad * Q) entries: Xpad (i+1, j+1, v) meets Q (k, c, σ) when k = j+1 -/
def lhs (X : List Ent) (Q : List (Nat × Nat × Int)) : List Ent :=
  X.flatMap fun e => Q.filterMap fun q =>
    if q.1 = e.c + 1 then some ⟨e.r + 1, q.2.1, q.2.2 * e.re, q.2.2 * e.im⟩ else none

/-- (Q * conj X) entries: Q (r, k, σ) meets X (i, j, v) when i = k -/
def rhs (X : List Ent) (Q : List (Nat × Nat × Int)) : List Ent :=
  Q.flatMap fun q => X.filterMap fun e =>
    if e.r = q.2.1 then some ⟨q.1, e.c, q.2.2 * e.re, -(q.2.2 * e.im)⟩ else none

/-- total value at a position -/
def valAt (L : List Ent) (r c : Nat) : Int × Int :=
  L.foldl (fun acc e => if e.r = r ∧ e.c = c then (acc.1 + e.re, acc.2 + e.im) else acc) (0, 0)

/-- support positions of both sides -/
def positions (A B : List Ent) : List (Nat × Nat) := (A ++ B).map fun e => (e.r, e.c)

def fixesTable (X : List Ent) : Bool :=
  [0, 1].all fun o => [0, 1, 2, 3].all fun s =>
    let Q := table o s
    let A := lhs X Q; let B := rhs X Q
    (positions A B).all fun p => valAt A p.1 p.2 == valAt B p.1 p.2

theorem colour_fixes_table : (gens.take 8).all fixesTable = true := by decide

/-- control: the W directions do not fix the table -/
theorem w8_breaks : fixesTable (gens.getD 8 []) = false := by decide
theorem w9_breaks : fixesTable (gens.getD 9 []) = false := by decide

/-- electric charge 3 X_10 + X_11 fixes the table -/
def scaled (n : Int) (X : List Ent) : List Ent := X.map fun e => ⟨e.r, e.c, n * e.re, n * e.im⟩
theorem charge_fixes_table : fixesTable (scaled 3 (gens.getD 10 []) ++ gens.getD 11 []) = true := by decide
theorem t3_alone_breaks : fixesTable (gens.getD 10 []) = false := by decide

#print axioms colour_fixes_table
#print axioms charge_fixes_table
end Step8SparseTable
