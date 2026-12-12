import Mathlib
import CarrierDistinctions

/-!
# The structure of the 20 realised status patterns

`CarrierDistinctions` shows that exactly 20 of the 32 vectors `(O, R, A, C, F) ∈ Bool⁵` are the
single-replay status of some registration (`realised_iff_ok`). This file asks what structure those
20 patterns carry, whether that structure is preserved by composition, and whether it selects the
number five or a 3 + 2 split of the five conditions.

## What is proved

**Why 12 are forbidden** (`forbidden_iff`, `forbidden_eq`, `forbidden_reason_counts`). Every
forbidden vector has O false. Without O the registration has at most one possibility
(`subsingleton_of_not_O`), and then
* R holds (`R_of_not_O`): there are no two possibilities to confuse;
* C forces A (`A_of_not_O_of_C`): the one possibility carries at most one mark, so a one-element
  list holds every mark;
* a failure of C forces F (`F_of_not_O_of_not_C`): C fails only if some possibility carries two
  marks, and that is the only possibility, so every possibility carries a mark.
These are the only constraints (`realised_iff_constraints`, from `realised_iff_ok`). The 12 split
8 (R fails) + 2 (C without A) + 2 (neither C nor F).

**Composition** (side-by-side join, the composition of `CarrierDistinctions`).
* `join_status`: R, A, C, F of a join are the conjunctions of the parts' values; O of a join holds
  if O holds on either part, and also whenever both parts are non-empty (`O_join_of_nonempty`).
* `status_not_compositional`: O is **not** compositional. The empty registration and the
  one-possibility-one-mark registration have the same status `(0,1,1,1,1)`, but joining each with
  itself gives O false and O true respectively. So no operation on status vectors describes
  composition, and the claim "composition acts on Bool⁵ by componentwise ∧" is false in the
  O coordinate.
* `no_compositional_encoding`: consequently, for every `k` and every operation on codes, no
  encoding of status into `Bool^k` that turns joins into that operation is injective on the
  realised statuses. A faithful composition-preserving carrier of all five conditions does not
  exist.
* `rest_compositional`, `rest_surjective`: the part (R, A, C, F) is compositional: joins act on
  it by componentwise ∧, and all 16 values occur. It is the full meet-semilattice `Bool⁴`.
* `inf_embedding_lower_bound`, `compositional_count_eq_four`: an injective ∧-homomorphism
  `Boolⁿ → Boolᵏ` needs `n ≤ k`, so the composition-preserving faithful carrier of the
  compositional part has exactly 4 Boolean coordinates (the 4 meet-irreducibles of `Bool⁴`).

**Order structure of the 20** (as a subset of `Bool⁵`).
* `not_inf_closed`: not closed under componentwise ∧.
* `sup_closed`, `top_realised`: closed under componentwise ∨, with top `(1,1,1,1,1)`.
* `minimal_eq`: no bottom; exactly three minimal elements `(1,0,0,0,0)`, `(0,1,0,0,1)`,
  `(0,1,1,1,0)`.
* `meetIrreducible_eq`: exactly five realised statuses have a single upper cover in the realised
  set: the five coatoms (all true but one coordinate). With a bottom adjoined the 20 form a
  lattice whose meet-irreducibles are these five.
* `sup_embedding_lower_bound`, `sup_embedding_five`: an injective ∨-preserving encoding of the 20
  into `Boolᵏ` needs `k ≥ 5`, and the identity achieves 5. So 5 is forced by the order (∨)
  structure of the realised set, but ∨ is not the composition law.

**Symmetry.**
* `perm_stabilizer`: the only permutation of the five coordinates preserving the realised set is
  the identity (so also the only one preserving it together with ∧ or ∨). Orbits: 1+1+1+1+1.
* `signed_stabilizer`: allowing complementation of coordinates as well, the stabiliser has
  exactly two elements: the identity and `τ`, which swaps A and F and complements C. Orbits on
  coordinates: {O}, {R}, {C}, {A, F}. `τ` does not preserve ∧ or ∨.

**Adjacency** (Hamming distance 1 within the 20).
* `connected`: every realised status is within 4 single flips of `(1,1,1,1,1)` through realised
  statuses, so the graph is connected.
* `degree_counts`: degrees 2, 3, 4, 5 occur 2, 2, 12, 4 times.
* `flip_counts`, `no_coordinate_always_flippable`: flipping O, R, A, C, F keeps a realised status
  realised in 8, 16, 18, 18, 18 of the 20 cases; no coordinate is freely flippable everywhere.

## Verdicts and what stays open

* Composition does not preserve the five-component status: O (at least two possibilities) is a
  cardinality threshold, not a conjunction, and is not determined by the parts' statuses. A
  composition-preserving faithful Boolean carrier exists only for (R, A, C, F) and needs exactly
  four coordinates. So composition-preserving encoding does **not** force five; it forces four
  plus a non-compositional O.
* Five is forced by the ∨-order structure (five meet-irreducibles), but that structure is not the
  native composition.
* No symmetry selects 3 + 2. The permutation symmetry is trivial. The signed symmetry pairs A
  with F and fixes O, R, C (orbits 1+1+1+2); it is compatible with the split {O, A, F} | {R, C}
  but does not single it out (it is equally compatible with {A, F} | {O, R, C}), and it is
  incompatible with {O, A} | {R, C, F}.
-/

namespace ToE.StatusStructure

open ToE.SixConditions ToE.CarrierDistinctions

/-- A single-replay status `(O, R, A, C, F)`. -/
abbrev Status := Fin 5 → Bool

theorem binf (a b : Bool) : a ⊓ b = (a && b) := rfl
theorem bsup (a b : Bool) : a ⊔ b = (a || b) := rfl

/-! ## 1. The twelve forbidden statuses -/

def forbiddenSet : Finset Status := Finset.univ.filter (fun v => okb v = false)

theorem card_forbidden : forbiddenSet.card = 12 := by decide

/-- The twelve forbidden vectors, listed. -/
theorem forbidden_eq : forbiddenSet =
    {![false, false, false, false, false], ![false, false, false, false, true],
     ![false, false, false, true, false], ![false, false, false, true, true],
     ![false, false, true, false, false], ![false, false, true, false, true],
     ![false, false, true, true, false], ![false, false, true, true, true],
     ![false, true, false, false, false], ![false, true, false, true, false],
     ![false, true, false, true, true], ![false, true, true, false, false]} := by decide

/-- A status is forbidden exactly when O fails and one of the three reasons applies. -/
theorem forbidden_iff (v : Status) : okb v = false ↔ v 0 = false ∧
    (v 1 = false ∨ (v 3 = true ∧ v 2 = false) ∨ (v 3 = false ∧ v 4 = false)) := by
  revert v; decide

/-- The three reasons are disjoint and account for 8 + 2 + 2 = 12. -/
theorem forbidden_reason_counts :
    (forbiddenSet.filter (fun v => v 1 = false)).card = 8 ∧
    (forbiddenSet.filter (fun v => v 1 = true ∧ v 3 = true ∧ v 2 = false)).card = 2 ∧
    (forbiddenSet.filter (fun v => v 1 = true ∧ v 3 = false ∧ v 4 = false)).card = 2 := by
  decide

section Reasons
variable {s : System} {t : Nat}

/-- Without O there is at most one possibility. -/
theorem subsingleton_of_not_O (hO : ¬ CondO s) : ∀ a b : s.Ω, a = b := fun a b => by
  by_contra hab; exact hO ⟨a, b, hab⟩

/-- Without O, R holds: no two possibilities can share a mark. -/
theorem R_of_not_O (hO : ¬ CondO s) : RAt s t :=
  fun x y _ _ _ => subsingleton_of_not_O hO x y

/-- Without O, C forces A: the single possibility carries at most one mark, which a one-element
list holds. -/
theorem A_of_not_O_of_C (hO : ¬ CondO s) (hC : CAt s t) : AAt s t := by
  have sub := subsingleton_of_not_O hO
  classical
  by_cases hex : ∃ x l, s.reg x l t
  · obtain ⟨x, l, hxl⟩ := hex
    refine ⟨[l], fun y m hym => ?_⟩
    rw [sub y x] at hym
    simp [hC x m l hym hxl]
  · exact ⟨[], fun y m hym => (hex ⟨y, m, hym⟩).elim⟩

/-- Without O, a failure of C forces F: C fails only through a possibility carrying a mark,
and that possibility is the only one. -/
theorem F_of_not_O_of_not_C (hO : ¬ CondO s) (hC : ¬ CAt s t) : FAt s t := by
  have sub := subsingleton_of_not_O hO
  simp only [CAt, not_forall] at hC
  obtain ⟨x, l, m, hl, _, _⟩ := hC
  exact fun y => ⟨l, sub x y ▸ hl⟩

end Reasons

/-- These three implications are the only constraints. -/
theorem realised_iff_constraints (v : Status) : Realised v ↔
    (v 0 = true ∨ (v 1 = true ∧ (v 3 = true → v 2 = true) ∧ (v 3 = false → v 4 = true))) := by
  rw [realised_iff_ok]; revert v; decide

/-! ## 2. Composition -/

section Composition
variable {s₁ s₂ : System} {t : Nat} {v w : Status}

theorem O_join_right (h : CondO s₂) : CondO (join s₁ s₂) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨.inr a, .inr b, fun e => hab (Sum.inr_injective e)⟩

/-- Joining two non-empty registrations always gives O. -/
theorem O_join_of_nonempty (h₁ : Nonempty s₁.Ω) (h₂ : Nonempty s₂.Ω) : CondO (join s₁ s₂) :=
  ⟨.inl h₁.some, .inr h₂.some, Sum.inl_ne_inr⟩

/-- **Status of a join.** R, A, C, F are conjunctions; O holds if it holds on either part. -/
theorem join_status (h₁ : Realises s₁ t v) (h₂ : Realises s₂ t w) :
    (RAt (join s₁ s₂) t ↔ (v 1 && w 1) = true) ∧ (AAt (join s₁ s₂) t ↔ (v 2 && w 2) = true) ∧
    (CAt (join s₁ s₂) t ↔ (v 3 && w 3) = true) ∧ (FAt (join s₁ s₂) t ↔ (v 4 && w 4) = true) ∧
    ((v 0 || w 0) = true → CondO (join s₁ s₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [R_join, h₁.2.1, h₂.2.1, Bool.and_eq_true]
  · rw [A_join, h₁.2.2.1, h₂.2.2.1, Bool.and_eq_true]
  · rw [C_join, h₁.2.2.2.1, h₂.2.2.2.1, Bool.and_eq_true]
  · rw [F_join, h₁.2.2.2.2, h₂.2.2.2.2, Bool.and_eq_true]
  · intro h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact O_join _ _ (h₁.1.2 h)
    · exact O_join_right (h₂.1.2 h)

end Composition

/-- One possibility carrying one mark. -/
abbrev uOne : System := ⟨Unit, Unit, fun _ _ _ => True⟩

/-- The status `(0,1,1,1,1)`: everything but O. -/
def e0 : Status := ![false, true, true, true, true]

/-- The all-true status. -/
def top : Status := fun _ => true

theorem uOne_R : RAt uOne 0 := fun _ _ _ _ _ => rfl
theorem uOne_A : AAt uOne 0 := ⟨[()], fun _ _ _ => List.mem_singleton.2 rfl⟩
theorem uOne_C : CAt uOne 0 := fun _ _ _ _ _ => rfl
theorem uOne_F : FAt uOne 0 := fun _ => ⟨(), trivial⟩

theorem nil_realises : Realises nil 0 e0 :=
  ⟨iff_of_false nil_O (by decide), iff_of_true nil_R rfl, iff_of_true nil_A rfl,
    iff_of_true nil_C rfl, iff_of_true nil_F rfl⟩

theorem uOne_realises : Realises uOne 0 e0 :=
  ⟨iff_of_false (unit_O _) (by decide), iff_of_true uOne_R rfl, iff_of_true uOne_A rfl,
    iff_of_true uOne_C rfl, iff_of_true uOne_F rfl⟩

theorem not_O_join_nil : ¬ CondO (join nil nil) := by
  rintro ⟨a | a, _, _⟩ <;> exact a.elim

theorem join_nil_realises : Realises (join nil nil) 0 e0 :=
  ⟨iff_of_false not_O_join_nil (by decide), iff_of_true ((R_join _ _ _).2 ⟨nil_R, nil_R⟩) rfl,
    iff_of_true ((A_join _ _ _).2 ⟨nil_A, nil_A⟩) rfl,
    iff_of_true ((C_join _ _ _).2 ⟨nil_C, nil_C⟩) rfl,
    iff_of_true ((F_join _ _ _).2 ⟨nil_F, nil_F⟩) rfl⟩

theorem join_uOne_realises : Realises (join uOne uOne) 0 top :=
  ⟨iff_of_true (O_join_of_nonempty ⟨()⟩ ⟨()⟩) rfl,
    iff_of_true ((R_join _ _ _).2 ⟨uOne_R, uOne_R⟩) rfl,
    iff_of_true ((A_join _ _ _).2 ⟨uOne_A, uOne_A⟩) rfl,
    iff_of_true ((C_join _ _ _).2 ⟨uOne_C, uOne_C⟩) rfl,
    iff_of_true ((F_join _ _ _).2 ⟨uOne_F, uOne_F⟩) rfl⟩

/-- **O is not compositional.** Two pairs of registrations with identical statuses `(e0, e0)`
have joins of different status (`e0` and `top`). So no operation on status vectors describes
composition. -/
theorem status_not_compositional :
    ¬ ∃ op : Status → Status → Status, ∀ (s₁ s₂ : System) (t : Nat) (v w u : Status),
      Realises s₁ t v → Realises s₂ t w → Realises (join s₁ s₂) t u → u = op v w := by
  rintro ⟨op, h⟩
  have h1 := h nil nil 0 e0 e0 e0 nil_realises nil_realises join_nil_realises
  have h2 := h uOne uOne 0 e0 e0 top uOne_realises uOne_realises join_uOne_realises
  have := congrFun (h1.trans h2.symm) 0
  exact absurd this (by decide)

/-- **No faithful composition-preserving encoding of the five-component status.** For any
number `k` of Boolean coordinates and any operation `op` on codes (componentwise ∧ included),
an encoding that turns joins into `op` cannot be injective on the realised statuses. -/
theorem no_compositional_encoding {k : Nat} (φ : Status → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (hφ : ∀ (s₁ s₂ : System) (t : Nat) (v w u : Status),
      Realises s₁ t v → Realises s₂ t w → Realises (join s₁ s₂) t u → φ u = op (φ v) (φ w)) :
    ¬ Set.InjOn φ {v | Realised v} := by
  intro hinj
  have h1 := hφ nil nil 0 e0 e0 e0 nil_realises nil_realises join_nil_realises
  have h2 := hφ uOne uOne 0 e0 e0 top uOne_realises uOne_realises join_uOne_realises
  have := hinj ⟨_, _, join_uOne_realises⟩ ⟨_, _, nil_realises⟩ (h2.trans h1.symm)
  exact absurd (congrFun this 0) (by decide)

/-- The (R, A, C, F) part of a status. -/
def rest (v : Status) : Fin 4 → Bool := fun i => v i.succ

/-- **The (R, A, C, F) part is compositional**: joins act on it by componentwise ∧. -/
theorem rest_compositional {s₁ s₂ : System} {t : Nat} {v w u : Status}
    (h₁ : Realises s₁ t v) (h₂ : Realises s₂ t w) (h : Realises (join s₁ s₂) t u) :
    rest u = rest v ⊓ rest w := by
  have key : ∀ (a b c : Bool) (P Q R : Prop), (R ↔ P ∧ Q) → (R ↔ c = true) → (P ↔ a = true) →
      (Q ↔ b = true) → c = (a && b) := by
    intro a b c P Q R hj hc ha hb
    rw [Bool.eq_iff_iff, ← hc, hj, ha, hb, Bool.and_eq_true]
  funext i
  simp only [Pi.inf_apply, binf, rest]
  fin_cases i
  · exact key _ _ _ _ _ _ (R_join _ _ _) h.2.1 h₁.2.1 h₂.2.1
  · exact key _ _ _ _ _ _ (A_join _ _ _) h.2.2.1 h₁.2.2.1 h₂.2.2.1
  · exact key _ _ _ _ _ _ (C_join _ _ _) h.2.2.2.1 h₁.2.2.2.1 h₂.2.2.2.1
  · exact key _ _ _ _ _ _ (F_join _ _ _) h.2.2.2.2 h₁.2.2.2.2 h₂.2.2.2.2

/-- All 16 values of (R, A, C, F) occur (with O true). -/
theorem rest_surjective (x : Fin 4 → Bool) : ∃ v, Realised v ∧ rest v = x :=
  ⟨Fin.cons true x, ok_imp_realised rfl, funext fun _ => rfl⟩

/-- **An injective ∧-homomorphism `Boolⁿ → Boolᵏ` needs `n ≤ k`.** Each coatom (all true but
coordinate `i`) needs its own coordinate in the code. -/
theorem inf_embedding_lower_bound {n k : Nat} (φ : (Fin n → Bool) → (Fin k → Bool))
    (hφ : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) (hinj : Function.Injective φ) : n ≤ k := by
  let c : Fin n → Fin n → Bool := fun i j => decide (j ≠ i)
  let u : Fin n → Fin n → Bool := fun i j => decide (j = i)
  have huc : ∀ i l, l ≠ i → u i ⊓ c l = u i := by
    intro i l hli
    funext j
    by_cases h : j = i
    · subst h; simp [u, c, Ne.symm hli]
    · simp [u, c, h]
  have hu0 : ∀ i, u i ⊓ c i = ⊥ := by
    intro i; funext j
    by_cases h : j = i <;> simp [u, c, h]
  have hne : ∀ i, u i ≠ ⊥ := fun i h => by
    have := congrFun h i; simp [u] at this
  have hJ : ∀ i, ∃ j, φ (u i) j = true ∧ φ (c i) j = false := by
    intro i
    have h1 : φ (u i) ≠ φ (u i) ⊓ φ (c i) := by
      rw [← hφ, hu0]; exact fun h => hne i (hinj h)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
    refine ⟨j, ?_⟩
    simp only [Pi.inf_apply, binf] at hj
    cases a : φ (u i) j <;> cases b : φ (c i) j <;> simp_all
  choose J hJ using hJ
  have hJinj : Function.Injective J := by
    intro i l h
    by_contra hil
    have e := congrFun (hφ (u i) (c l)) (J i)
    rw [huc i l (Ne.symm hil)] at e
    have hl := (hJ l).2
    rw [← h] at hl
    simp [Pi.inf_apply, (hJ i).1, hl] at e
  simpa using Fintype.card_le_of_injective J hJinj

/-- **The compositional part needs exactly four Boolean coordinates**: four suffice (identity),
and an injective ∧-homomorphism from `Bool⁴` needs at least four. -/
theorem compositional_count_eq_four :
    (∃ φ : (Fin 4 → Bool) → (Fin 4 → Bool), (∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) ∧
      Function.Injective φ) ∧
    ∀ {k : Nat} (φ : (Fin 4 → Bool) → (Fin k → Bool)), (∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) →
      Function.Injective φ → 4 ≤ k :=
  ⟨⟨id, fun _ _ => rfl, Function.injective_id⟩, fun φ hφ hinj => inf_embedding_lower_bound φ hφ hinj⟩

/-! ## 3. Order structure of the realised set -/

/-- Not closed under componentwise ∧: `(1,0,0,0,0) ∧ (0,1,1,1,1) = 0` is forbidden. -/
theorem not_inf_closed : okb ![true, false, false, false, false] = true ∧ okb e0 = true ∧
    okb (![true, false, false, false, false] ⊓ e0) = false := by decide

/-- Closed under componentwise ∨. -/
theorem sup_closed : ∀ v w : Status, okb v = true → okb w = true → okb (v ⊔ w) = true := by
  decide

theorem top_realised : okb top = true := by decide

/-- Componentwise order, as a Boolean test. -/
def le5 (v w : Status) : Bool := (List.finRange 5).all fun i => !v i || w i

/-- No bottom: exactly three minimal realised statuses. -/
theorem minimal_eq : realisedSet.filter (fun v => ∀ w ∈ realisedSet, le5 w v = true → w = v) =
    {![true, false, false, false, false], ![false, true, false, false, true],
     ![false, true, true, true, false]} := by decide

/-- The upper covers of `v` inside the realised set. -/
def upperCovers (v : Status) : Finset Status :=
  realisedSet.filter (fun w => w ≠ v ∧ le5 v w = true ∧
    ∀ u ∈ realisedSet, (le5 v u && le5 u w) = true → u = v ∨ u = w)

/-- The coatoms of `Bool⁵`: all true but one coordinate. -/
def coatom (i : Fin 5) : Status := fun j => decide (j ≠ i)

theorem coatom_realised : ∀ i, okb (coatom i) = true := by decide

/-- **Exactly five meet-irreducibles**: the realised statuses with a single upper cover are the
five coatoms. -/
theorem meetIrreducible_eq : realisedSet.filter (fun v => (upperCovers v).card = 1) =
    Finset.univ.image coatom := by decide

theorem card_meetIrreducible :
    (realisedSet.filter (fun v => (upperCovers v).card = 1)).card = 5 := by decide

/-- **An injective ∨-preserving encoding of the 20 needs five Boolean coordinates.** -/
theorem sup_embedding_lower_bound {k : Nat} (ψ : Status → (Fin k → Bool))
    (hsup : ∀ v w, okb v = true → okb w = true → ψ (v ⊔ w) = ψ v ⊔ ψ w)
    (hinj : Set.InjOn ψ {v | okb v = true}) : 5 ≤ k := by
  have hct : ∀ i, coatom i ⊔ top = top := by decide
  have hcc : ∀ i l, i ≠ l → coatom i ⊔ coatom l = top := by decide
  have hne : ∀ i, coatom i ≠ top := by decide
  have hJ : ∀ i, ∃ j, ψ (coatom i) j = false ∧ ψ top j = true := by
    intro i
    have h1 : ψ (coatom i) ≠ ψ top := fun h =>
      hne i (hinj (coatom_realised i) top_realised h)
    have h2 := hsup _ _ (coatom_realised i) top_realised
    rw [hct] at h2
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
    refine ⟨j, ?_⟩
    have h3 := congrFun h2 j
    simp only [Pi.sup_apply, bsup] at h3
    generalize ψ (coatom i) j = p at hj h3 ⊢
    generalize ψ top j = q at hj h3 ⊢
    revert hj h3; cases p <;> cases q <;> simp
  choose J hJ using hJ
  have hJinj : Function.Injective J := by
    intro i l h
    by_contra hil
    have e := congrFun (hsup _ _ (coatom_realised i) (coatom_realised l)) (J i)
    rw [hcc i l hil] at e
    have hl := (hJ l).1
    rw [← h] at hl
    simp [Pi.sup_apply, (hJ i).1, (hJ i).2, hl] at e
  simpa using Fintype.card_le_of_injective J hJinj

/-- Five coordinates suffice (identity). -/
theorem sup_embedding_five : ∃ ψ : Status → (Fin 5 → Bool),
    (∀ v w, ψ (v ⊔ w) = ψ v ⊔ ψ w) ∧ Function.Injective ψ :=
  ⟨id, fun _ _ => rfl, Function.injective_id⟩

/-! ## 4. Symmetry -/

/-- Permute coordinates by `a` and complement those flagged by `m`. -/
def signed (a : Fin 5 → Fin 5) (m : Fin 5 → Bool) (v : Status) : Status :=
  fun i => xor (m i) (v (a i))

/-- Seven test vectors that rule out every non-symmetry. -/
def tests : List Status :=
  [![false, false, false, false, false], ![false, false, true, true, true],
   ![false, true, false, true, false], ![false, true, true, true, false],
   ![false, true, false, false, true], ![false, true, true, false, false],
   ![false, true, false, true, true]]

def distinct5 (a : Fin 5 → Fin 5) : Bool :=
  a 0 != a 1 && a 0 != a 2 && a 0 != a 3 && a 0 != a 4 && a 1 != a 2 && a 1 != a 3 &&
    a 1 != a 4 && a 2 != a 3 && a 2 != a 4 && a 3 != a 4

def passes (a : Fin 5 → Fin 5) (m : Fin 5 → Bool) : Bool :=
  tests.all fun v => okb (signed a m v) == okb v

/-- The identity, or `τ`. -/
def target (a : Fin 5 → Fin 5) (m : Fin 5 → Bool) : Bool :=
  (a 0 == 0 && a 1 == 1 && a 2 == 2 && a 3 == 3 && a 4 == 4 &&
    !m 0 && !m 1 && !m 2 && !m 3 && !m 4) ||
  (a 0 == 0 && a 1 == 1 && a 2 == 4 && a 3 == 3 && a 4 == 2 &&
    !m 0 && !m 1 && !m 2 && m 3 && !m 4)

theorem core : ∀ a0 a1 a2 a3 a4 : Fin 5, distinct5 ![a0, a1, a2, a3, a4] = true →
    ∀ m0 m1 m2 m3 m4 : Bool, passes ![a0, a1, a2, a3, a4] ![m0, m1, m2, m3, m4] = true →
    target ![a0, a1, a2, a3, a4] ![m0, m1, m2, m3, m4] = true := by
  decide

/-- The nontrivial signed symmetry: swap A and F, complement C. -/
def tauMask : Fin 5 → Bool := ![false, false, false, true, false]

theorem tau_symmetry : ∀ v : Status,
    okb (signed (Equiv.swap (2 : Fin 5) 4) tauMask v) = okb v := by decide

theorem tuple_a (a : Fin 5 → Fin 5) : (![a 0, a 1, a 2, a 3, a 4] : Fin 5 → Fin 5) = a := by
  funext i; fin_cases i <;> rfl

theorem tuple_m (m : Fin 5 → Bool) : (![m 0, m 1, m 2, m 3, m 4] : Fin 5 → Bool) = m := by
  funext i; fin_cases i <;> rfl

/-- **Signed stabiliser.** A permutation `σ` with complement mask `m` preserves the realised set
exactly when it is the identity with no complement, or `τ` (swap A, F; complement C). -/
theorem signed_stabilizer (σ : Equiv.Perm (Fin 5)) (m : Fin 5 → Bool) :
    (∀ v, okb (signed σ m v) = okb v) ↔
      (σ = 1 ∧ m = fun _ => false) ∨ (σ = Equiv.swap 2 4 ∧ m = tauMask) := by
  constructor
  · intro h
    have hd : ∀ i j : Fin 5, i ≠ j → σ i ≠ σ j := fun i j hij e => hij (σ.injective e)
    have hdist : distinct5 ![σ 0, σ 1, σ 2, σ 3, σ 4] = true := by
      simp [distinct5, hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide),
        hd 0 4 (by decide), hd 1 2 (by decide), hd 1 3 (by decide), hd 1 4 (by decide),
        hd 2 3 (by decide), hd 2 4 (by decide), hd 3 4 (by decide)]
    have hpass : passes ![σ 0, σ 1, σ 2, σ 3, σ 4] ![m 0, m 1, m 2, m 3, m 4] = true := by
      rw [tuple_a, tuple_m]; simp [passes, h]
    have ht := core _ _ _ _ _ hdist _ _ _ _ _ hpass
    simp only [target, Matrix.cons_val, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, n0⟩, n1⟩, n2⟩, n3⟩, n4⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, n0⟩, n1⟩, n2⟩, n3⟩, n4⟩
    · left
      refine ⟨Equiv.ext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;> simp_all
    · right
      refine ⟨Equiv.ext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;>
        simp_all [tauMask, Equiv.swap_apply_of_ne_of_ne]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · intro v
      have : signed (⇑(1 : Equiv.Perm (Fin 5))) (fun _ => false) v = v := by
        funext i; simp [signed]
      rw [this]
    · exact tau_symmetry

/-- **Permutation stabiliser is trivial.** The only permutation of the five coordinates that
preserves the realised set is the identity. -/
theorem perm_stabilizer (σ : Equiv.Perm (Fin 5)) :
    (∀ v : Status, okb (v ∘ σ) = okb v) ↔ σ = 1 := by
  have e : ∀ v : Status, signed σ (fun _ => false) v = v ∘ σ := fun v => by
    funext i; simp [signed]
  constructor
  · intro h
    rcases (signed_stabilizer σ (fun _ => false)).1 (fun v => by rw [e]; exact h v) with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd (congrFun h2 3) (by decide)
  · rintro rfl v; rfl

/-! ## 5. Adjacency -/

/-- Hamming distance one. -/
def adj (v w : Status) : Prop := (Finset.univ.filter (fun i => v i ≠ w i)).card = 1

instance (v w : Status) : Decidable (adj v w) := by unfold adj; infer_instance

def degree (v : Status) : Nat := (realisedSet.filter (adj v)).card

theorem degree_counts :
    (realisedSet.filter (fun v => degree v = 2)).card = 2 ∧
    (realisedSet.filter (fun v => degree v = 3)).card = 2 ∧
    (realisedSet.filter (fun v => degree v = 4)).card = 12 ∧
    (realisedSet.filter (fun v => degree v = 5)).card = 4 := by decide

/-- One step of growth through realised neighbours. -/
def step (S : Finset Status) : Finset Status :=
  S ∪ realisedSet.filter (fun w => ∃ v ∈ S, adj v w)

/-- **Connected**: four steps from the all-true status reach all 20. -/
theorem connected : step (step (step (step {top}))) = realisedSet := by decide

def flip (i : Fin 5) (v : Status) : Status := Function.update v i (!v i)

/-- How many realised statuses stay realised under a flip of each coordinate. -/
theorem flip_counts :
    (List.finRange 5).map (fun i => (realisedSet.filter (fun v => okb (flip i v) = true)).card)
      = [8, 16, 18, 18, 18] := by decide

theorem no_coordinate_always_flippable :
    ∀ i : Fin 5, ∃ v ∈ realisedSet, okb (flip i v) = false := by decide

end ToE.StatusStructure
