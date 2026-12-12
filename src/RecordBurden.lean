import Mathlib

/-!
# Does least burden select C, R and F? A non-circular test

GM's burden Υ = |Δ_M| + |Δ_X| + |Δ_E| counts the residuals of C, R and F (`Upsilon.lean`), so
"least Υ gives C, R and F" holds by definition (`upsilon_zero_iff_kappa`), and Υ presupposes
finitely many possibilities (A). That cannot test whether least burden *selects* them.

Here burden is the size of the record, defined without the conditions: a registration gives
each possibility x a finite record r x of marks, and the burden is Σ_x |r x|. The tier-2 job,
separation, is required: distinct possibilities have distinct records (r injective).

* `burden_ge` and `burden_eq_iff_single`: with F (every record nonempty), the burden is at least
  |Ω|, with equality exactly when every record is a single mark.
* `least_is_kappa`: at that minimum the registration is an injective count κ, so C and R hold.
  So least record burden **selects C and R**, given separation and F.
* `burden_ge_pred`: without F, a separating registration has burden at least |Ω| − 1;
  `unrecorded_attains` shows that bound is reached with one possibility unrecorded. So least
  burden does **not** select F: it leaves exactly one possibility without a record, unless F is
  taken as definitional (a possibility never recorded is not one of the world's possibilities).
* A is not selected either: the burden is a finite sum only over finitely many possibilities,
  so A is a precondition of the selection principle, not one of its outputs.
-/

namespace ToE.RecordBurden

variable {Ω Λ : Type} [Fintype Ω] [DecidableEq Λ]

/-- The size of the record. -/
def burden (r : Ω → Finset Λ) : ℕ := ∑ x, (r x).card

theorem burden_ge (r : Ω → Finset Λ) (hF : ∀ x, (r x).Nonempty) :
    Fintype.card Ω ≤ burden r := by
  rw [Fintype.card_eq_sum_ones, burden]
  exact Finset.sum_le_sum fun x _ => (hF x).card_pos

theorem burden_eq_iff_single (r : Ω → Finset Λ) (hF : ∀ x, (r x).Nonempty) :
    burden r = Fintype.card Ω ↔ ∀ x, (r x).card = 1 := by
  rw [Fintype.card_eq_sum_ones, burden, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun x _ => (hF x).card_pos]
  exact ⟨fun h x => (h x (Finset.mem_univ x)).symm, fun h x _ => (h x).symm⟩

/-- Least record burden, with separation and F, is an injective count κ: C and R. -/
theorem least_is_kappa (r : Ω → Finset Λ) (hF : ∀ x, (r x).Nonempty)
    (hsep : Function.Injective r) (hmin : burden r = Fintype.card Ω) :
    ∃ κ : Ω → Λ, Function.Injective κ ∧ ∀ x, r x = {κ x} := by
  have h1 := (burden_eq_iff_single r hF).1 hmin
  choose κ hκ using fun x => Finset.card_eq_one.1 (h1 x)
  refine ⟨κ, fun x y hxy => hsep ?_, hκ⟩
  rw [hκ x, hκ y, hxy]

/-- Without F, separation still costs at least |Ω| − 1. -/
theorem burden_ge_pred [DecidableEq Ω] (r : Ω → Finset Λ) (hsep : Function.Injective r) :
    Fintype.card Ω - 1 ≤ burden r := by
  classical
  set E := Finset.univ.filter fun x => r x = ∅ with hE
  have hE1 : E.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hE, Finset.mem_filter] at ha hb
    exact hsep (ha.2.trans hb.2.symm)
  have hle : ∀ x ∈ Finset.univ, (if r x = ∅ then 0 else 1) ≤ (r x).card := by
    intro x _
    split_ifs with h
    · exact Nat.zero_le _
    · exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)
  have hsum := Finset.sum_le_sum hle
  have hcount : ∑ x, (if r x = ∅ then 0 else 1) = Fintype.card Ω - E.card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hcount] at hsum
  unfold burden
  omega

/-- The bound is reached: two possibilities, one recorded, one not. -/
theorem unrecorded_attains :
    ∃ r : Bool → Finset Unit, Function.Injective r ∧ ¬ (∀ x, (r x).Nonempty) ∧
      burden r = Fintype.card Bool - 1 := by
  refine ⟨fun x => if x then {()} else ∅, ?_, ?_, ?_⟩
  · intro x y h; cases x <;> cases y <;> simp_all
  · intro h; simpa using h false
  · decide

end ToE.RecordBurden
