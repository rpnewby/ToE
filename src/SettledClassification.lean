import Mathlib
import ConditionLattice

/-!
# Classification of settled universes by their final records (NA-F1 v2, GCPU-10)

Protocol: rpnewby/GRA `docs/NA_F1_PROTOCOL_v2.md` ("Classification theorem sought"), committed before
this file.

A system *settles at* `N` when its registration is the same at every replay from `N` on. Its
*final record* is the relation between all possibilities and the marks used at `N`. Two final
records are isomorphic when a bijection of possibilities and a bijection of used marks carry one
relation onto the other.

* `usedEquiv`: for a settled system the marks used from `N` on are exactly the marks used at `N`.
* `evEquiv_of_finalIso`: settled systems with isomorphic final records have identical eventual
  behaviour (`ConditionLattice.EvEquiv`).
* `finalIso_of_evEquiv`: conversely, settled systems with identical eventual behaviour have
  isomorphic final records, whatever replays witness the equivalence.
* `settled_classification`: **for settled systems, identical eventual behaviour is exactly
  isomorphism of final records.**
* `realise`: every relation in which each mark is carried by some possibility is, up to
  isomorphism, the final record of a settled system (the constant one), so every such type occurs.
* `P_iff_matching`: on a settled system the six say exactly that the final record is a bijection
  between at least two possibilities and finitely many used marks.

Reading (prose; the quotient construction is not formalised here). On settled systems, a condition
that respects eventual equivalence is determined by a set of isomorphism types of supported
relations (every mark carried by some possibility), and the six are the types that are finite
perfect matchings on at least two possibilities. Systems that never settle are not classified here:
that needs an invariant of the whole tail, since snapshots alone do not determine it. Corrected
after independent review (19 December 2026): the realisation needs the support condition.
-/

namespace ToE.SettledClassification

open ToE.SixConditions ToE.ConditionLattice

/-- The registration is unchanged from replay `N` on. -/
def SettledAt (s : System) (N : ℕ) : Prop := ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ s.reg x l N

/-- The marks used at replay `N`. -/
abbrev finalUsed (s : System) (N : ℕ) : Type := {l : s.Λ // ∃ x, s.reg x l N}

/-- Isomorphic final records. -/
structure FinalIso (s s' : System) (N N' : ℕ) where
  eΩ : s.Ω ≃ s'.Ω
  eΛ : finalUsed s N ≃ finalUsed s' N'
  rel : ∀ x (l : finalUsed s N), s.reg x l.1 N ↔ s'.reg (eΩ x) (eΛ l).1 N'

/-- Settled: the marks used from `N` on are the marks used at `N`. -/
def usedEquiv {s : System} {N : ℕ} (h : SettledAt s N) : usedFrom s N ≃ finalUsed s N where
  toFun l := ⟨l.1, by obtain ⟨x, t, ht, hr⟩ := l.2; exact ⟨x, (h t ht x l.1).1 hr⟩⟩
  invFun l := ⟨l.1, by obtain ⟨x, hr⟩ := l.2; exact ⟨x, N, le_rfl, hr⟩⟩
  left_inv l := rfl
  right_inv l := rfl

theorem evEquiv_of_finalIso {s s' : System} {N N' : ℕ} (hs : SettledAt s N)
    (hs' : SettledAt s' N') (e : FinalIso s s' N N') : EvEquiv s s' := by
  refine ⟨N, N', ⟨e.eΩ, ((usedEquiv hs).trans e.eΛ).trans (usedEquiv hs').symm, ?_⟩⟩
  intro x l t
  rw [hs (N + t) (Nat.le_add_right N t), hs' (N' + t) (Nat.le_add_right N' t)]
  exact e.rel x ((usedEquiv hs) l)

/-- A mark used at the settling replay is used from any replay on. -/
theorem used_from_any {s : System} {N : ℕ} (h : SettledAt s N) (A : ℕ) (l : finalUsed s N) :
    ∃ x t, A ≤ t ∧ s.reg x l.1 t := by
  obtain ⟨x, hr⟩ := l.2
  exact ⟨x, max A N, le_max_left _ _, (h (max A N) (le_max_right _ _) x l.1).2 hr⟩

/-- Transport of a final mark through an eventual isomorphism. -/
theorem transport {s s' : System} {N N' A B : ℕ} (hs : SettledAt s N) (hs' : SettledAt s' N')
    (e : EvIsoAt s s' A B) (x : s.Ω) (l : usedFrom s A) :
    s.reg x l.1 N ↔ s'.reg (e.eΩ x) (e.eΛ l).1 N' := by
  have h := e.reg_iff x l (N + N')
  rw [hs (A + (N + N')) (by omega), hs' (B + (N + N')) (by omega)] at h
  exact h

theorem finalIso_of_evEquiv {s s' : System} {N N' : ℕ} (hs : SettledAt s N)
    (hs' : SettledAt s' N') (h : EvEquiv s s') : Nonempty (FinalIso s s' N N') := by
  obtain ⟨A, B, ⟨e⟩⟩ := h
  -- forward and backward maps on final marks
  let f : finalUsed s N → finalUsed s' N' := fun l =>
    ⟨(e.eΛ ⟨l.1, used_from_any hs A l⟩).1, by
      obtain ⟨x, hr⟩ := l.2
      exact ⟨e.eΩ x, (transport hs hs' e x ⟨l.1, used_from_any hs A l⟩).1 hr⟩⟩
  let g : finalUsed s' N' → finalUsed s N := fun m =>
    ⟨(e.eΛ.symm ⟨m.1, used_from_any hs' B m⟩).1, by
      obtain ⟨y, hr⟩ := m.2
      refine ⟨e.eΩ.symm y, ?_⟩
      have := (transport hs hs' e (e.eΩ.symm y) (e.eΛ.symm ⟨m.1, used_from_any hs' B m⟩)).2
      rw [Equiv.apply_symm_apply] at this
      refine this ?_
      rw [show ((e.eΛ (e.eΛ.symm ⟨m.1, used_from_any hs' B m⟩)).1 : s'.Λ) = m.1 from
        congrArg Subtype.val (e.eΛ.apply_symm_apply _)]
      exact hr⟩
  refine ⟨⟨e.eΩ, ⟨f, g, fun l => ?_, fun m => ?_⟩, fun x l => ?_⟩⟩
  · apply Subtype.ext
    simp only [f, g]
    convert congrArg Subtype.val (e.eΛ.symm_apply_apply ⟨l.1, used_from_any hs A l⟩) using 3
    rfl
  · apply Subtype.ext
    simp only [f, g]
    convert congrArg Subtype.val (e.eΛ.apply_symm_apply ⟨m.1, used_from_any hs' B m⟩) using 3
    rfl
  · exact transport hs hs' e x ⟨l.1, used_from_any hs A l⟩

/-- **For settled systems, identical eventual behaviour is isomorphism of final records.** -/
theorem settled_classification {s s' : System} {N N' : ℕ} (hs : SettledAt s N)
    (hs' : SettledAt s' N') : EvEquiv s s' ↔ Nonempty (FinalIso s s' N N') :=
  ⟨finalIso_of_evEquiv hs hs', fun ⟨e⟩ => evEquiv_of_finalIso hs hs' e⟩

/-- The constant system with a given relation. -/
def constant (X Y : Type) (ρ : X → Y → Prop) : System where
  Ω := X
  Λ := Y
  reg x l _ := ρ x l

/-- **Every relation in which each mark is carried by some possibility is, up to isomorphism, the
final record of a settled system.** A mark carried by nobody is not part of a final record, so the
support condition is needed. -/
theorem realise (X Y : Type) (ρ : X → Y → Prop) (hsupp : ∀ y, ∃ x, ρ x y) :
    SettledAt (constant X Y ρ) 0 ∧ ∃ e : finalUsed (constant X Y ρ) 0 ≃ Y,
      ∀ x l, (constant X Y ρ).reg x l.1 0 ↔ ρ x (e l) :=
  ⟨fun _ _ _ _ => Iff.rfl, ⟨⟨fun l => l.1, fun y => ⟨y, hsupp y⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => Iff.rfl⟩⟩

/-- **On a settled system, the six say exactly that the final record is a bijection between at
least two possibilities and finitely many used marks.** -/
theorem P_iff_matching {s : System} {N : ℕ} (hs : SettledAt s N) :
    P s ↔ CondO s ∧ Finite (finalUsed s N) ∧
      ∃ e : s.Ω ≃ finalUsed s N, ∀ x (l : finalUsed s N), s.reg x l.1 N ↔ l = e x := by
  classical
  constructor
  · intro hP
    obtain ⟨N₀, κ, hg, hinj, ⟨L, hL⟩, -⟩ := P_imp_Q s hP
    have hk : ∀ x l, s.reg x l N ↔ l = κ x := fun x l => by
      rw [← hs (max N N₀) (le_max_left _ _) x l]
      exact hg _ (le_max_right _ _) x l
    let e0 : s.Ω → finalUsed s N := fun x => ⟨κ x, x, (hk x _).2 rfl⟩
    have hbij : Function.Bijective e0 := by
      refine ⟨fun x y h => hinj x y (congrArg Subtype.val h), fun l => ?_⟩
      obtain ⟨x, hx⟩ := l.2
      exact ⟨x, Subtype.ext ((hk x l.1).1 hx).symm⟩
    let e := Equiv.ofBijective e0 hbij
    haveI : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
    haveI : Finite s.Ω := Finite.of_injective (fun x => (⟨κ x, hL x⟩ : {l // l ∈ L}))
      fun x y h => hinj x y (congrArg Subtype.val h)
    refine ⟨hP.1, Finite.of_equiv _ e, e, fun x l => ?_⟩
    rw [hk x l.1]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · rintro ⟨hO, hfin, e, hrel⟩
    haveI := Fintype.ofFinite (finalUsed s N)
    refine Q_imp_P s ⟨N, fun x => (e x).1, fun t ht x l => ?_, fun x y h => ?_, ?_, ?_⟩
    · rw [hs t ht x l]
      constructor
      · intro h
        exact congrArg Subtype.val ((hrel x ⟨l, x, h⟩).1 h)
      · intro h
        have := (hrel x (e x)).2 rfl
        rw [h]
        exact this
    · exact e.injective (Subtype.ext h)
    · refine ⟨(Finset.univ.image fun l : finalUsed s N => l.1).toList, fun x => ?_⟩
      rw [Finset.mem_toList, Finset.mem_image]
      exact ⟨e x, Finset.mem_univ _, rfl⟩
    · obtain ⟨a, b, hab⟩ := hO
      exact ⟨a, b, fun h => hab (e.injective (Subtype.ext h))⟩

end ToE.SettledClassification
