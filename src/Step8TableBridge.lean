import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic

/-!
Sparse-list to matrix bridge for the Step 8 Higgs table condition (8 Dec 2026).
Generic over a commutative star ring `R` with an element `I` (instantiate `R = ℂ`, `I = Complex.I`).

* `sum_entry_apply`: an entry of a sum of single-entry matrices is the integer pair summed over the
  matching list entries, mapped by `toR a b = a + b * I`.
* `mul_table_apply`, `table_mul_apply`: multiplying by a signed partial permutation picks one entry.
-/

namespace Step8TableBridge

set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] [StarRing R]

structure LE15 where
  row : Fin 15
  col : Fin 15
  re : Int
  im : Int

def toR (I : R) (a b : Int) : R := (a : R) + (b : R) * I

def entryMatrix (I : R) (e : LE15) : Matrix (Fin 15) (Fin 15) R := fun i j =>
  if i = e.row ∧ j = e.col then toR I e.re e.im else 0

def vre (L : List LE15) (i j : Fin 15) : Int :=
  (L.map fun e => if i = e.row ∧ j = e.col then e.re else 0).sum
def vim (L : List LE15) (i j : Fin 15) : Int :=
  (L.map fun e => if i = e.row ∧ j = e.col then e.im else 0).sum

theorem toR_add (I : R) (a b c d : Int) : toR I (a + c) (b + d) = toR I a b + toR I c d := by
  simp [toR]; ring

theorem sum_entry_apply (I : R) (L : List LE15) (i j : Fin 15) :
    (L.map (entryMatrix I)).sum i j = toR I (vre L i j) (vim L i j) := by
  induction L with
  | nil => simp [vre, vim, toR]
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih, vre, vim]
    rw [toR_add]
    congr 1
    simp only [entryMatrix]
    split_ifs <;> simp [toR]

theorem star_toR (I : R) (hI : star I = -I) (a b : Int) : star (toR I a b) = toR I a (-b) := by
  simp [toR, star_add, star_mul', hI]

/-- signed partial permutation given column-wise: column `c` has its only entry `σ` at row `k`. -/
theorem mul_table_apply {n m : Type*} [Fintype n] [DecidableEq n] {p : Type*}
    (A : Matrix p n R) (Q : Matrix n m R) (c : m) (k : n) (σ : R)
    (hQ : ∀ k', Q k' c = if k' = k then σ else 0) (r : p) :
    (A * Q) r c = A r k * σ := by
  simp [Matrix.mul_apply, hQ]

theorem mul_table_apply_zero {n m : Type*} [Fintype n] {p : Type*}
    (A : Matrix p n R) (Q : Matrix n m R) (c : m) (hQ : ∀ k', Q k' c = 0) (r : p) :
    (A * Q) r c = 0 := by
  simp [Matrix.mul_apply, hQ]

/-- signed partial permutation given row-wise: row `r` has its only entry `σ` at column `k`. -/
theorem table_mul_apply {n m : Type*} [Fintype n] [DecidableEq n] {p : Type*}
    (Q : Matrix m n R) (B : Matrix n p R) (r : m) (k : n) (σ : R)
    (hQ : ∀ k', Q r k' = if k' = k then σ else 0) (c : p) :
    (Q * B) r c = σ * B k c := by
  simp [Matrix.mul_apply, hQ]

theorem table_mul_apply_zero {n m : Type*} [Fintype n] {p : Type*}
    (Q : Matrix m n R) (B : Matrix n p R) (r : m) (hQ : ∀ k', Q r k' = 0) (c : p) :
    (Q * B) r c = 0 := by
  simp [Matrix.mul_apply, hQ]

#print axioms sum_entry_apply
#print axioms star_toR
#print axioms mul_table_apply
#print axioms table_mul_apply

/-! ## Assembly: the table condition from a finite integer certificate -/

/-- row lookup of the signed table: row `r` (padded, Fin 16) has entry `σ` at column `k` -/
abbrev RowLook := Fin 16 → Option (Fin 15 × Int)
/-- column lookup: column `c` has entry `σ` at padded row `k` -/
abbrev ColLook := Fin 15 → Option (Fin 16 × Int)

def tableMat (ρ : RowLook) : Matrix (Fin 16) (Fin 15) R := fun r c =>
  match ρ r with
  | some (k, σ) => if c = k then (σ : R) else 0
  | none => 0

/-- the two lookups describe the same table (finite, decidable form) -/
def consistentB (ρ : RowLook) (κ : ColLook) : Bool :=
  ((List.finRange 16).all fun r => match ρ r with
    | some (c, σ) => κ c == some (r, σ)
    | none => true) &&
  ((List.finRange 15).all fun c => match κ c with
    | some (r, σ) => ρ r == some (c, σ)
    | none => true)

theorem consistent_of (ρ : RowLook) (κ : ColLook) (h : consistentB ρ κ = true) :
    ∀ r c σ, ρ r = some (c, σ) ↔ κ c = some (r, σ) := by
  simp only [consistentB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  intro r c σ
  constructor
  · intro hr
    have := h1 r (List.mem_finRange r)
    rw [hr] at this
    simpa using this
  · intro hc
    have := h2 c (List.mem_finRange c)
    rw [hc] at this
    simpa using this

/-- padded generator: row and column 0 are the singlet, untouched -/
def pad (X : Matrix (Fin 15) (Fin 15) R) : Matrix (Fin 16) (Fin 16) R := fun r k =>
  if h : r.val = 0 ∨ k.val = 0 then 0
  else X ⟨r.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩

def padVre (L : List LE15) (r k : Fin 16) : Int :=
  if h : r.val = 0 ∨ k.val = 0 then 0 else vre L ⟨r.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
def padVim (L : List LE15) (r k : Fin 16) : Int :=
  if h : r.val = 0 ∨ k.val = 0 then 0 else vim L ⟨r.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩

/-- integer certificate, one position at a time -/
def certAt (L : List LE15) (ρ : RowLook) (κ : ColLook) (r : Fin 16) (c : Fin 15) : Bool :=
  let lhs : Int × Int := match κ c with
    | some (k, σ) => (σ * padVre L r k, σ * padVim L r k)
    | none => (0, 0)
  let rhs : Int × Int := match ρ r with
    | some (k, σ) => (σ * vre L k c, -(σ * vim L k c))
    | none => (0, 0)
  lhs == rhs

def cert (L : List LE15) (ρ : RowLook) (κ : ColLook) : Bool :=
  (List.finRange 16).all fun r => (List.finRange 15).all fun c => certAt L ρ κ r c

theorem toR_smul (I : R) (σ a b : Int) : toR I a b * (σ : R) = toR I (σ * a) (σ * b) := by
  simp [toR]; ring

theorem table_condition (I : R) (hI : star I = -I) (L : List LE15) (ρ : RowLook) (κ : ColLook)
    (hcB : consistentB ρ κ = true) (h : cert L ρ κ = true) :
    pad ((L.map (entryMatrix I)).sum) * tableMat ρ =
      tableMat ρ * ((L.map (entryMatrix I)).sum).map star := by
  have hc := consistent_of ρ κ hcB
  ext r c
  have hrc : certAt L ρ κ r c = true := by
    simp only [cert, List.all_eq_true] at h
    exact h r (List.mem_finRange r) c (List.mem_finRange c)
  -- left side through the column lookup
  have hL : (pad ((L.map (entryMatrix I)).sum) * (tableMat ρ : Matrix (Fin 16) (Fin 15) R)) r c =
      match κ c with
      | some (k, σ) => toR I (σ * padVre L r k) (σ * padVim L r k)
      | none => 0 := by
    rcases hk : κ c with _ | ⟨k, σ⟩
    · apply mul_table_apply_zero
      intro k'
      simp only [tableMat]
      rcases hr : ρ k' with _ | ⟨c', σ'⟩
      · rfl
      · simp only
        split_ifs with hcc
        · subst hcc; have := (hc k' c σ').mp hr; rw [hk] at this; exact absurd this (by simp)
        · rfl
    · rw [mul_table_apply _ _ c k (σ : R)]
      · simp only [pad, padVre, padVim]
        split_ifs with h0
        · simp [toR]
        · rw [sum_entry_apply, toR_smul]
      · intro k'
        simp only [tableMat]
        rcases hr : ρ k' with _ | ⟨c', σ'⟩
        · simp only
          split_ifs with hkk
          · subst hkk; have := (hc k' c σ).mpr hk; rw [hr] at this; exact absurd this (by simp)
          · rfl
        · simp only
          by_cases hcc : c = c'
          · subst hcc
            have h1 := (hc k' c σ').mp hr
            rw [hk] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            simp
          · simp only [hcc, if_false]
            split_ifs with hkk
            · subst hkk; have h1 := (hc k' c σ).mpr hk; rw [hr] at h1
              simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact absurd h1.1.symm hcc
            · rfl
  -- right side through the row lookup
  have hR : ((tableMat ρ : Matrix (Fin 16) (Fin 15) R) * ((L.map (entryMatrix I)).sum).map star) r c =
      match ρ r with
      | some (k, σ) => toR I (σ * vre L k c) (-(σ * vim L k c))
      | none => 0 := by
    rcases hr : ρ r with _ | ⟨k, σ⟩
    · apply table_mul_apply_zero
      intro k'; simp [tableMat, hr]
    · rw [table_mul_apply _ _ r k (σ : R)]
      · rw [Matrix.map_apply, sum_entry_apply, star_toR I hI, mul_comm, toR_smul]
        congr 1; ring
      · intro k'; simp [tableMat, hr]
  rw [hL, hR]
  simp only [certAt, beq_iff_eq] at hrc
  rcases hk : κ c with _ | ⟨k, σ⟩ <;> rcases hr : ρ r with _ | ⟨k', σ'⟩ <;>
    simp only [hk, hr, Prod.mk.injEq] at hrc ⊢
  · rw [← hrc.1, ← hrc.2]; simp [toR]
  · rw [hrc.1, hrc.2]; simp [toR]
  · rw [hrc.1, hrc.2]

#print axioms table_condition

end Step8TableBridge
