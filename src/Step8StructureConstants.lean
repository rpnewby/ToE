import Step8TableInstance
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination

/-!
Integer structure constants of the 12 admitted generators (9 Dec 2026).

For the sparse generator lists `gen a` (Gaussian-integer entries), the kernel checks
  * `gen a` is anti-Hermitian: its conjugate transpose equals its negation;
  * `X_a X_b - X_b X_a = Σ_c C_abc X_c` with the integer table `Ctab` (from structure_constants.json).
Soundness lemmas transfer both checks to complex matrices `(gen a).map (entryMatrix I)).sum`.
-/

open Matrix

namespace Step8StructureConstants

open Step8TableBridge Step8TableInstance Step8SparseTable

set_option linter.unusedSectionVars false

def Ctab : List (List (List Int)) := [
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0],
   [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
]

def Cf (a b c : Nat) : Int := ((Ctab.getD a []).getD b []).getD c 0

def prodL (A B : List LE15) : List LE15 :=
  A.flatMap fun e => B.filterMap fun f =>
    if e.col = f.row then some ⟨e.row, f.col, e.re * f.re - e.im * f.im, e.re * f.im + e.im * f.re⟩
    else none

def scaleL (n : Int) (A : List LE15) : List LE15 := A.map fun e => ⟨e.row, e.col, n * e.re, n * e.im⟩

def adjL (A : List LE15) : List LE15 := A.map fun e => ⟨e.col, e.row, e.re, -e.im⟩

def commL (A B : List LE15) : List LE15 := prodL A B ++ scaleL (-1) (prodL B A)

def rhsL (a b : Nat) : List LE15 :=
  (List.finRange 12).flatMap fun c => if Cf a b c.val = 0 then [] else scaleL (Cf a b c.val) (gen c.val)

def sameM (A B : List LE15) : Bool :=
  (List.finRange 15).all fun i => (List.finRange 15).all fun j =>
    vre A i j == vre B i j && vim A i j == vim B i j

def antiOK (a : Nat) : Bool := sameM (adjL (gen a)) (scaleL (-1) (gen a))
def bracketOK (a : Nat) : Bool :=
  (List.finRange 12).all fun b => sameM (commL (gen a) (gen b.val)) (rhsL a b.val)

theorem anti_ok : (List.range 12).all antiOK = true := by decide +kernel
theorem bracket_ok0 : bracketOK 0 = true := by decide +kernel
theorem bracket_ok1 : bracketOK 1 = true := by decide +kernel
theorem bracket_ok2 : bracketOK 2 = true := by decide +kernel
theorem bracket_ok3 : bracketOK 3 = true := by decide +kernel
theorem bracket_ok4 : bracketOK 4 = true := by decide +kernel
theorem bracket_ok5 : bracketOK 5 = true := by decide +kernel
theorem bracket_ok6 : bracketOK 6 = true := by decide +kernel
theorem bracket_ok7 : bracketOK 7 = true := by decide +kernel
theorem bracket_ok8 : bracketOK 8 = true := by decide +kernel
theorem bracket_ok9 : bracketOK 9 = true := by decide +kernel
theorem bracket_ok10 : bracketOK 10 = true := by decide +kernel
theorem bracket_ok11 : bracketOK 11 = true := by decide +kernel

theorem bracket_ok (a : Fin 12) : bracketOK a.val = true := by
  fin_cases a
  exacts [bracket_ok0, bracket_ok1, bracket_ok2, bracket_ok3, bracket_ok4, bracket_ok5,
    bracket_ok6, bracket_ok7, bracket_ok8, bracket_ok9, bracket_ok10, bracket_ok11]

/-! Soundness over a commutative ring with `I * I = -1`. -/

section Sound

variable {R : Type*} [CommRing R] [StarRing R]

abbrev SM (I : R) (A : List LE15) : Matrix (Fin 15) (Fin 15) R := (A.map (entryMatrix I)).sum

theorem sameM_sound (I : R) {A B : List LE15} (h : sameM A B = true) : SM I A = SM I B := by
  ext i j
  simp only [SM, sum_entry_apply]
  simp only [sameM, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq] at h
  rw [(h i j).1, (h i j).2]

theorem SM_append (I : R) (A B : List LE15) : SM I (A ++ B) = SM I A + SM I B := by
  simp [SM, List.map_append, List.sum_append]

theorem SM_scale (I : R) (n : Int) (A : List LE15) : SM I (scaleL n A) = (n : R) • SM I A := by
  induction A with
  | nil => simp [SM, scaleL]
  | cons e A ih =>
    simp only [SM, scaleL, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih]; congr 1
    ext i j
    simp only [entryMatrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp [toR] ; ring

theorem em_mul_em (I : R) (hI : I * I = -1) (e f : LE15) :
    entryMatrix I e * entryMatrix I f =
      if e.col = f.row then
        entryMatrix I ⟨e.row, f.col, e.re * f.re - e.im * f.im, e.re * f.im + e.im * f.re⟩
      else 0 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single e.col (fun k _ hk => by simp [entryMatrix, hk])
    (by simp)]
  by_cases hc : e.col = f.row
  · rw [if_pos hc]
    simp only [entryMatrix]
    by_cases hi : i = e.row <;> by_cases hj : j = f.col <;> simp [hi, hj, hc, toR]
    linear_combination (↑e.im * ↑f.im : R) * hI
  · rw [if_neg hc, Matrix.zero_apply]
    simp [entryMatrix, hc]

def rowL (e : LE15) (B : List LE15) : List LE15 := B.filterMap fun f =>
  if e.col = f.row then some ⟨e.row, f.col, e.re * f.re - e.im * f.im, e.re * f.im + e.im * f.re⟩
  else none

theorem em_mul_SM (I : R) (hI : I * I = -1) (e : LE15) (B : List LE15) :
    entryMatrix I e * SM I B = SM I (rowL e B) := by
  induction B with
  | nil => simp [SM, rowL]
  | cons f B ihB =>
    simp only [SM, rowL, List.map_cons, List.sum_cons, Matrix.mul_add] at ihB ⊢
    rw [ihB, em_mul_em I hI]
    by_cases hc : e.col = f.row
    · simp [hc, List.filterMap_cons]
    · simp [hc, List.filterMap_cons]

theorem SM_prod (I : R) (hI : I * I = -1) (A B : List LE15) :
    SM I A * SM I B = SM I (prodL A B) := by
  induction A with
  | nil => simp [SM, prodL]
  | cons e A ih =>
    have hsplit : prodL (e :: A) B = rowL e B ++ prodL A B := by
      simp [prodL, rowL, List.flatMap_cons]
    rw [hsplit, SM_append, ← em_mul_SM I hI, ← ih]
    simp only [SM, List.map_cons, List.sum_cons, Matrix.add_mul]

theorem SM_rhs (I : R) (a b : Nat) :
    SM I (rhsL a b) = ∑ c : Fin 12, (Cf a b c.val : R) • SM I (gen c.val) := by
  rw [Fin.sum_univ_def, rhsL]
  induction (List.finRange 12) with
  | nil => simp [SM]
  | cons c l ih =>
    rw [List.flatMap_cons, SM_append, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases h : Cf a b c.val = 0
    · simp [h, SM]
    · simp only [h, if_false]; exact SM_scale I _ _

theorem bracket_sound (I : R) (hI : I * I = -1) (a b : Fin 12) :
    SM I (gen a.val) * SM I (gen b.val) - SM I (gen b.val) * SM I (gen a.val) =
      ∑ c : Fin 12, (Cf a.val b.val c.val : R) • SM I (gen c.val) := by
  have h := bracket_ok a
  simp only [bracketOK, List.all_eq_true, List.mem_finRange, true_implies] at h
  rw [← SM_rhs, ← sameM_sound I (h b), commL, SM_append, SM_scale, ← SM_prod I hI,
    ← SM_prod I hI]
  simp [sub_eq_add_neg]

theorem vre_adj (A : List LE15) (i j : Fin 15) : vre (adjL A) i j = vre A j i := by
  induction A with
  | nil => simp [vre, adjL]
  | cons e A ih =>
    simp only [vre, adjL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; congr 1
    by_cases h1 : i = e.col <;> by_cases h2 : j = e.row <;> simp [h1, h2]

theorem vim_adj (A : List LE15) (i j : Fin 15) : vim (adjL A) i j = - vim A j i := by
  induction A with
  | nil => simp [vim, adjL]
  | cons e A ih =>
    simp only [vim, adjL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, neg_add]; congr 1
    by_cases h1 : i = e.col <;> by_cases h2 : j = e.row <;> simp [h1, h2]

theorem adj_sound (I : R) (hI : star I = -I) (A : List LE15) : SM I (adjL A) = (SM I A)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [SM, sum_entry_apply]
  rw [star_toR I hI, vre_adj, vim_adj]

theorem anti_sound (I : R) (hI : star I = -I) (a : Fin 12) :
    (SM I (gen a.val))ᴴ = - SM I (gen a.val) := by
  have h := anti_ok
  simp only [List.all_eq_true, List.mem_range] at h
  rw [← adj_sound I hI, sameM_sound I (h a.val a.isLt), SM_scale]
  simp

end Sound

end Step8StructureConstants

#print axioms Step8StructureConstants.bracket_sound
#print axioms Step8StructureConstants.anti_sound
