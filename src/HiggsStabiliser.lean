import A2Assembly

/-!
# The A2 Higgs table is infinitesimally invariant under colour and electric charge

P17-1 bounded repair (19 Dec 2026), the Higgs half of `AmendedCovariance`. The fifteen
states are the two- and four-element subsets of `{0,…,4}` (`A2Assembly.states`), read as
wedge basis vectors. An elementary matrix `E a b` (sending `e b` to `e a`) acts on them as a
derivation (`dE`): it replaces `b` by `a`, with sign `(-1)^k`, `k` the number of elements
strictly between `a` and `b`.

The A2 table (`A2Assembly.assembleA2`) is a sum over the four sectors of a family coefficient
times a fixed signed pairing pattern (`pat`), forward and reverse. Each pattern is annihilated
by the nine generators of `{A ⊕ 0 ⊕ (-tr A) : A ∈ gl(3)}`: colour on coordinates `0,1,2`
together with the charge direction `H = diag(1,1,1,0,-3)`, coordinate `3` fixed. With the weak
coordinates `3` and `4` swapped relative to `ElectricCharge`, the conventional Hermitian charge is
`Q = -H/3`. This is a Lie-algebra statement: it says nothing about components of the stabiliser
group other than the identity component (`-I₅` also fixes every pattern).

Scope: infinitesimal invariance only; the group-level statement for the connected subgroup
and the lift to the flattened 192 × 180 carrier are not formalised here. That the wedge
reading of `states` is the physical representation is a premise.
-/

namespace ToE.HiggsStabiliser

variable {m n : Type*}

open ToE.A2Assembly Matrix

/-- Number of elements of `S` strictly between `a` and `b`. -/
def between (S : Finset (Fin 5)) (a b : Fin 5) : ℕ :=
  (S.filter (fun c => (a < c ∧ c < b) ∨ (b < c ∧ c < a))).card

/-- Derivation action of `E a b` on the fifteen wedge states. -/
def dE (a b : Fin 5) : Matrix (Fin 15) (Fin 15) ℤ := fun k' k =>
  if b ∈ states k ∧ (a = b ∨ a ∉ states k) ∧ states k' = insert a ((states k).erase b)
  then (-1) ^ between (states k) a b else 0

/-- Integer copy of `A2Assembly.sign`. -/
def signZ (t : Fin 16) : ℤ := if t=2 ∨ t=3 ∨ t=7 ∨ t=8 ∨ t=11 ∨ t=14 then 1 else -1

/-- The signed pairing pattern of sector `s`, forward (`true`) or reverse (`false`). -/
def pat (s : Fin 4) (fw : Bool) : Matrix (Fin 16) (Fin 15) ℤ := fun t c =>
  if t ≠ 12 ∧ sector t = s ∧ forward t = fw ∧ c = source t then
    (if fw then signZ t else signZ (reverse t)) else 0

/-- Extend a state action by zero on the singlet row `0`. -/
def rowLift {R : Type*} [Zero R] (D : Matrix (Fin 15) (Fin 15) R) : Matrix (Fin 16) (Fin 16) R :=
  fun i j => if h : i ≠ 0 ∧ j ≠ 0 then D (i.pred h.1) (j.pred h.2) else 0

/-- The infinitesimal invariance condition. -/
def Annihilates (D : Matrix (Fin 15) (Fin 15) ℤ) (M : Matrix (Fin 16) (Fin 15) ℤ) : Prop :=
  rowLift D * M + M * Dᵀ = 0

instance (D M) : Decidable (Annihilates D M) := by unfold Annihilates; infer_instance


/-! ## The nine generators, checked by the kernel over ℤ -/

theorem gen_01 : ∀ s fw, Annihilates (dE 0 1) (pat s fw) := by decide

theorem gen_02 : ∀ s fw, Annihilates (dE 0 2) (pat s fw) := by decide

theorem gen_10 : ∀ s fw, Annihilates (dE 1 0) (pat s fw) := by decide

theorem gen_12 : ∀ s fw, Annihilates (dE 1 2) (pat s fw) := by decide

theorem gen_20 : ∀ s fw, Annihilates (dE 2 0) (pat s fw) := by decide

theorem gen_21 : ∀ s fw, Annihilates (dE 2 1) (pat s fw) := by decide

theorem gen_diag0 : ∀ s fw, Annihilates (dE 0 0 - dE 4 4) (pat s fw) := by decide

theorem gen_diag1 : ∀ s fw, Annihilates (dE 1 1 - dE 4 4) (pat s fw) := by decide

theorem gen_diag2 : ∀ s fw, Annihilates (dE 2 2 - dE 4 4) (pat s fw) := by decide

/-! ## Complexification and linearity -/

/-- Complexification of an integer matrix. -/
def cz {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℂ := M.map (Int.cast)

/-- The complex invariance condition. -/
def AnnC (D : Matrix (Fin 15) (Fin 15) ℂ) (P : Matrix (Fin 16) (Fin 15) ℂ) : Matrix (Fin 16) (Fin 15) ℂ :=
  rowLift D * P + P * Dᵀ

theorem rowLift_cz (D : Matrix (Fin 15) (Fin 15) ℤ) : cz (rowLift D) = rowLift (cz D) := by
  ext i j; simp only [cz, rowLift, Matrix.map_apply]; split_ifs <;> simp

theorem rowLift_add (D E : Matrix (Fin 15) (Fin 15) ℂ) : rowLift (D + E) = rowLift D + rowLift E := by
  ext i j; simp only [rowLift, Matrix.add_apply]; split_ifs <;> simp

theorem rowLift_smul (c : ℂ) (D : Matrix (Fin 15) (Fin 15) ℂ) : rowLift (c • D) = c • rowLift D := by
  ext i j; simp only [rowLift, Matrix.smul_apply]; split_ifs <;> simp

theorem annC_add (D E P) : AnnC (D + E) P = AnnC D P + AnnC E P := by
  simp only [AnnC, rowLift_add, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel

theorem annC_smul (c : ℂ) (D P) : AnnC (c • D) P = c • AnnC D P := by
  simp only [AnnC, rowLift_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_add]

theorem cz_eq (M : Matrix m n ℤ) : cz M = M.map (Int.castRingHom ℂ) := rfl

theorem annC_of_int {D : Matrix (Fin 15) (Fin 15) ℤ} {M : Matrix (Fin 16) (Fin 15) ℤ}
    (h : Annihilates D M) : AnnC (cz D) (cz M) = 0 := by
  unfold Annihilates at h
  have e : (rowLift D * M + M * Dᵀ).map (Int.castRingHom ℂ) =
      (0 : Matrix (Fin 16) (Fin 15) ℤ).map (Int.castRingHom ℂ) := by rw [h]
  rw [Matrix.map_add _ (map_add (Int.castRingHom ℂ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_zero _ (map_zero (Int.castRingHom ℂ))] at e
  have ht : (Dᵀ).map (Int.castRingHom ℂ) = (cz D)ᵀ := by ext i j; rfl
  rw [ht] at e
  rw [AnnC, ← rowLift_cz]
  exact e

/-! ## Every element of `{A ⊕ 0 ⊕ (-tr A)}` annihilates every pattern -/

/-- The state action of a matrix `X` on `F = ℂ⁵`, as a derivation. -/
def L (X : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 15) (Fin 15) ℂ := ∑ a, ∑ b, X a b • cz (dE a b)

/-- `X` lies in `{A ⊕ 0 ⊕ (-tr A) : A ∈ gl(3)}`. -/
structure InStab (X : Matrix (Fin 5) (Fin 5) ℂ) : Prop where
  zero : ∀ i j : Fin 5, (3 ≤ i.val ∨ 3 ≤ j.val) → ¬ (i = 4 ∧ j = 4) → X i j = 0
  trace : X 4 4 = -(X 0 0 + X 1 1 + X 2 2)

theorem L_decomp (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) :
    L X = X 0 1 • cz (dE 0 1) + X 0 2 • cz (dE 0 2) + X 1 0 • cz (dE 1 0) + X 1 2 • cz (dE 1 2)
      + X 2 0 • cz (dE 2 0) + X 2 1 • cz (dE 2 1) + X 0 0 • cz (dE 0 0 - dE 4 4)
      + X 1 1 • cz (dE 1 1 - dE 4 4) + X 2 2 • cz (dE 2 2 - dE 4 4) := by
  have hX := hS.zero
  have h44 := hS.trace
  ext i j
  simp only [L, Fin.sum_univ_five, hX 0 3 (by decide) (by decide), hX 0 4 (by decide) (by decide), hX 1 3 (by decide) (by decide), hX 1 4 (by decide) (by decide), hX 2 3 (by decide) (by decide), hX 2 4 (by decide) (by decide), hX 3 0 (by decide) (by decide), hX 3 1 (by decide) (by decide), hX 3 2 (by decide) (by decide), hX 3 3 (by decide) (by decide), hX 3 4 (by decide) (by decide), hX 4 0 (by decide) (by decide), hX 4 1 (by decide) (by decide), hX 4 2 (by decide) (by decide), hX 4 3 (by decide) (by decide), h44, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, zero_add, cz, Matrix.map_apply,
    Matrix.sub_apply, Int.cast_sub]
  ring

/-- **Infinitesimal invariance.** Every `X` in the colour-and-charge algebra annihilates every
signed pairing pattern of the A2 Higgs table. -/
theorem stab_annihilates (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (s : Fin 4) (fw : Bool) :
    AnnC (L X) (cz (pat s fw)) = 0 := by
  rw [L_decomp X hS]
  simp only [annC_add, annC_smul, annC_of_int (gen_01 s fw), annC_of_int (gen_02 s fw),
    annC_of_int (gen_10 s fw), annC_of_int (gen_12 s fw), annC_of_int (gen_20 s fw),
    annC_of_int (gen_21 s fw), annC_of_int (gen_diag0 s fw), annC_of_int (gen_diag1 s fw),
    annC_of_int (gen_diag2 s fw), smul_zero, add_zero]

/-! ## The A2 table: family coefficients times patterns -/

theorem pat_cast (s : Fin 4) (fw : Bool) (t : Fin 16) (c : Fin 15) :
    ((pat s fw t c : ℤ) : ℂ) = if sector t = s then
      (if t ≠ 12 ∧ forward t = fw ∧ c = source t then
        (if fw then (signZ t : ℂ) else (signZ (reverse t) : ℂ)) else 0) else 0 := by
  unfold pat
  by_cases h1 : sector t = s <;> by_cases h2 : t ≠ 12 ∧ forward t = fw ∧ c = source t <;>
    simp only [h1, h2, true_and, and_true, false_and, and_false, ite_true, ite_false] <;>
    (try split_ifs) <;> simp_all

theorem sign_cast (t : Fin 16) : sign t = (signZ t : ℂ) := by
  unfold sign signZ; split_ifs <;> simp

/-- One family block of the A2 table. -/
def block (fam : Fin 4 → Family) (f g : Fin 3) : Matrix (Fin 16) (Fin 15) ℂ :=
  fun t c => assembleA2 fam (0, f, t) (0, g, c)

theorem block_decomp (fam : Fin 4 → Family) (f g : Fin 3) :
    block fam f g = ∑ s, (fam s f g • cz (pat s true) + fam s g f • cz (pat s false)) := by
  ext t c
  simp only [block, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cz,
    Matrix.map_apply, pat_cast, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  unfold assembleA2
  simp only [ite_true]
  by_cases h12 : t = 12
  · simp [h12]
  · by_cases hc : c = source t
    · cases hf : forward t <;> simp [h12, hc, hf, sign_cast, mul_comm]
    · simp [h12, hc]

theorem annC_add_right (D : Matrix (Fin 15) (Fin 15) ℂ) (P Q) : AnnC D (P + Q) = AnnC D P + AnnC D Q := by
  simp only [AnnC, Matrix.mul_add, Matrix.add_mul]; abel

theorem annC_smul_right (D : Matrix (Fin 15) (Fin 15) ℂ) (c : ℂ) (P) : AnnC D (c • P) = c • AnnC D P := by
  simp only [AnnC, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- **The A2 Higgs table is infinitesimally invariant under colour and charge.** For every `X`
in `{A ⊕ 0 ⊕ (-tr A) : A ∈ gl(3)}` and every pair of families, the family block of the A2
table satisfies `rowLift (L X) * B + B * (L X)ᵀ = 0`, whatever the family matrices are. -/
theorem a2_block_annihilated (fam : Fin 4 → Family) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hS : InStab X) (f g : Fin 3) : AnnC (L X) (block fam f g) = 0 := by
  rw [block_decomp, Fin.sum_univ_four]
  simp only [annC_add_right, annC_smul_right, stab_annihilates X hS, smul_zero, add_zero]

end ToE.HiggsStabiliser
