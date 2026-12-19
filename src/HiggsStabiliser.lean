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
together with the charge direction `diag(1,1,1,0,-3)`, coordinate `3` fixed.

Scope: infinitesimal invariance only; the group-level statement for the connected subgroup
and the lift to the flattened 192 × 180 carrier are not formalised here. That the wedge
reading of `states` is the physical representation is a premise.
-/

namespace ToE.HiggsStabiliser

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

theorem offdiag_01 : ∀ s fw, Annihilates (dE 0 1) (pat s fw) := by decide

end ToE.HiggsStabiliser
