import Mathlib
import ConditionLattice

/-!
# Native selection of a reference, a carrier and a readout; the finite-record obstruction

Can the native conditions select, on their own, a reference permutation σ, a carrier (a labelling
of the possibilities by modes) and a readout (a function of the possibilities)? Earlier modules
answer one item at a time: σ is free across the models of any condition set containing the six
(`ChainClosure.any_superset_leaves_sigma_free`); both candidate readouts exist and pass the native
criteria tested (`InitialState.readout_choice_silent`); mode independence is a choice of code
(`CarrierContingency.global_choice_silent`). This module gives one argument for all three, and
for a start point, and closes the gap left open in `readout_choice_silent` (a condition that can
see readouts).

## Native means natural

A selection rule is native when it commutes with relabelling: whatever it picks for one system,
it picks the relabelled structure for a relabelled copy. That is the only way a rule can be read
off the system alone. Relabelling is taken in the weakest sense used so far, identical eventual
behaviour (`ConditionLattice.EvIsoAt`), and also in the strongest, identical histories
(`NullAndO.Iso`).

* `perm_aut`: every model of the six has, for every permutation π of its possibilities, an
  eventual self-equivalence acting on the possibilities as π. Its eventual symmetry is all of
  `Perm Ω`.
* `canon_aut`: `canon n` has the same symmetry over its whole history.
* The obstruction (`central_involution`, `central_eq_one`, `invariant_const`,
  `invariant_point`): structure fixed by all of `Perm Ω` is trivial. A permutation commuting with
  every permutation is an involution, and the identity once there are three possibilities. A
  function of the possibilities fixed by every permutation is constant: it records nothing. No
  point and no injective labelling is fixed once there are two possibilities.
* `native_selection`: on every model of the six, a native reference is an involution (the
  identity from three possibilities on), so it has no lasting motion and no complex structure
  (`ChainClosure.complex_from_sigma_only`); a native readout is constant; there is no native
  carrier labelling and no native start point. The same holds for rules natural only under
  identical histories, on `canon n` (`native_selection_canon`).
* `unique_selection_fixed`, `readout_criterion`, `reference_criterion`: any criterion invariant
  under the system's symmetries (in particular any isomorphism-invariant condition on a system
  together with a readout or a reference) that has exactly one solution picks a fixed one. So a
  richer notion of condition that sees readouts either selects the constant readout, selects
  none, or selects several. This answers the challenge recorded with `readout_choice_silent`.

What the system can carry instead is history: `refSys π` has reference π from its first two
registrations (`ChainClosure.any_superset_leaves_sigma_free`). A non-trivial reference, carrier
or readout is therefore initial data, never a consequence of the conditions or of the settled
world.

## The finite-record obstruction

`ChainClosure.su3_incompatible_records` shows that `SU(3)` keeps the record set `K` only through
its centre. The general reason: a linear map is fixed on the span of a set by its values on the
set, and maps keeping a finite set of records can only permute it.

* `restrict_finite`: the linear maps keeping a finite set `S` (sending `S` into `S`) have finitely
  many restrictions to `S`, and two of them that agree on `S` agree on its span
  (`agree_on_span`).
* `record_symmetries_finite`: if `S` spans, only finitely many linear maps keep `S`.
* `infinite_group_moves_records`: so every infinite set of linear maps, in particular every
  infinite group such as `U(1)` or `SU(3)` acting on a space spanned by finitely many records,
  contains a map that moves a record. On the span of the records any record-keeping group acts
  through a finite permutation group.

Nothing here adopts a premise. The obstruction is a negative result about what conditions can
select; it is kept as such.
-/

namespace ToE.NativeSelection

open ToE.SixConditions ToE.ConditionLattice ToE.NullAndO
open Function

/-! ## Symmetry of the models -/

/-- **Every model of the six is eventually fully symmetric.** For every permutation π of the
possibilities there is an eventual self-equivalence acting on them as π. -/
theorem perm_aut {s : System} (h : P s) (π : Equiv.Perm s.Ω) :
    ∃ N, ∃ e : EvIsoAt s s N N, ⇑e.eΩ = ⇑π := by
  obtain ⟨N, κ, hN, hinj, -, -⟩ := P_imp_Q s h
  let g := settledEquiv hN hinj
  refine ⟨N, ⟨π, g.symm.trans (π.trans g), fun x l t => ?_⟩, rfl⟩
  rw [hN (N + t) (by omega), hN (N + t) (by omega)]
  simp only [Equiv.trans_apply]
  rw [settledEquiv_val hN hinj]
  have key : ∀ y, l.1 = κ y ↔ g.symm l = y := fun y => by
    constructor
    · intro hl
      apply g.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hl
    · intro hl
      rw [← hl]
      exact (congrArg Subtype.val (Equiv.apply_symm_apply g l)).symm.trans
        (settledEquiv_val hN hinj (g.symm l))
  rw [key x]
  constructor
  · intro hl; rw [hl]
  · intro hl
    have := hinj _ _ hl
    exact π.injective this

/-- `canon n` is fully symmetric over its whole history. -/
def canon_aut {n : ℕ} (π : Equiv.Perm (Fin n)) : Iso (canon n) (canon n) :=
  ⟨π, π, fun x l _ => by
    change l = x ↔ π l = π x
    exact ⟨fun h => h ▸ rfl, fun h => π.injective h⟩⟩

/-! ## Structure fixed by every permutation is trivial -/

theorem exists_third {Ω : Type*} [DecidableEq Ω] (h3 : ∃ x y z : Ω, x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (a b : Ω) : ∃ c, c ≠ a ∧ c ≠ b := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := h3
  have hlt : ({a, b} : Finset Ω).card < ({x, y, z} : Finset Ω).card := by
    rw [Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
    exact Nat.lt_of_le_of_lt Finset.card_le_two (by norm_num)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

/-- A permutation commuting with every permutation is the identity once there are three
possibilities. -/
theorem central_eq_one {Ω : Type*} [DecidableEq Ω] (h3 : ∃ x y z : Ω, x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (σ : Equiv.Perm Ω) (hσ : ∀ π : Equiv.Perm Ω, ∀ x, σ (π x) = π (σ x)) : σ = 1 := by
  ext a
  by_contra hne'
  have hne : σ a ≠ a := hne'
  obtain ⟨c, hca, hcb⟩ := exists_third h3 a (σ a)
  have := hσ (Equiv.swap (σ a) c) a
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hca), Equiv.swap_apply_left] at this
  exact hcb this.symm

/-- **A native reference is an involution.** A permutation commuting with every permutation
satisfies σ (σ a) = a. -/
theorem central_involution {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω)
    (hσ : ∀ π : Equiv.Perm Ω, ∀ x, σ (π x) = π (σ x)) (a : Ω) : σ (σ a) = a := by
  by_contra h
  have h1 : σ a ≠ a := fun e => h (by rw [e, e])
  have h2 : σ (σ a) ≠ σ a := fun e => h1 (σ.injective e)
  have h3 : ∃ x y z : Ω, x ≠ y ∧ x ≠ z ∧ y ≠ z := ⟨a, σ a, σ (σ a), Ne.symm h1, Ne.symm h, Ne.symm h2⟩
  rw [central_eq_one h3 σ hσ] at h1
  exact h1 rfl

/-- **A native readout records nothing.** A function fixed by every permutation is constant. -/
theorem invariant_const {Ω M : Type*} [DecidableEq Ω] (q : Ω → M)
    (hq : ∀ π : Equiv.Perm Ω, ∀ x, q (π x) = q x) (a b : Ω) : q a = q b := by
  have := hq (Equiv.swap a b) a
  rw [Equiv.swap_apply_left] at this
  exact this.symm

/-- **No native carrier labelling.** An injective labelling fixed by every permutation exists only
with at most one possibility. -/
theorem invariant_injective {Ω M : Type*} [DecidableEq Ω] (q : Ω → M) (hinj : Injective q)
    (hq : ∀ π : Equiv.Perm Ω, ∀ x, q (π x) = q x) : Subsingleton Ω :=
  ⟨fun a b => hinj (invariant_const q hq a b)⟩

/-- **No native start point.** A point fixed by every permutation exists only with at most one
possibility. -/
theorem invariant_point {Ω : Type*} [DecidableEq Ω] (x₀ : Ω) (hx : ∀ π : Equiv.Perm Ω, π x₀ = x₀) :
    Subsingleton Ω :=
  ⟨fun a b => by
    have ha := hx (Equiv.swap a x₀)
    have hb := hx (Equiv.swap b x₀)
    rw [Equiv.swap_apply_right] at ha hb
    exact ha.trans hb.symm⟩

/-! ## Native rules -/

/-- A rule choosing a reference permutation for each system, natural under eventual
equivalence. -/
def NativeRef (sel : ∀ s : System, Equiv.Perm s.Ω) : Prop :=
  ∀ s s' N N' (e : EvIsoAt s s' N N') x, sel s' (e.eΩ x) = e.eΩ (sel s x)

/-- A rule choosing a function of the possibilities (a readout, or with injectivity a carrier
labelling) for each system, natural under eventual equivalence. -/
def NativeMap (M : Type) (sel : ∀ s : System, s.Ω → M) : Prop :=
  ∀ s s' N N' (e : EvIsoAt s s' N N') x, sel s' (e.eΩ x) = sel s x

/-- A rule choosing a point of each system, natural under eventual equivalence. -/
def NativePoint (sel : ∀ s : System, s.Ω) : Prop :=
  ∀ s s' N N' (e : EvIsoAt s s' N N'), sel s' = e.eΩ (sel s)

/-- **Native selection on the models of the six.** For every model `s` of the six: a native
reference is an involution, and the identity once `s` has three possibilities; a native readout
is constant; no native carrier labelling is injective; and no native start point exists, since
every model has at least two possibilities. -/
theorem native_selection {s : System} (h : P s) :
    (∀ sel, NativeRef sel → (∀ a, sel s (sel s a) = a) ∧
      ((∃ x y z : s.Ω, x ≠ y ∧ x ≠ z ∧ y ≠ z) → sel s = 1)) ∧
    (∀ (M : Type) sel, NativeMap M sel → ∀ a b, sel s a = sel s b) ∧
    (∀ (M : Type) sel, NativeMap M sel → ¬ Injective (sel s)) ∧
    (∀ sel, ¬ NativePoint sel) := by
  classical
  have hcomm : ∀ sel, NativeRef sel → ∀ π : Equiv.Perm s.Ω, ∀ x, sel s (π x) = π (sel s x) := by
    intro sel hsel π x
    obtain ⟨N, e, he⟩ := perm_aut h π
    have := hsel s s N N e x
    rw [he] at this
    exact this
  have hmap : ∀ (M : Type) sel, NativeMap M sel → ∀ π : Equiv.Perm s.Ω, ∀ x,
      sel s (π x) = sel s x := by
    intro M sel hsel π x
    obtain ⟨N, e, he⟩ := perm_aut h π
    have := hsel s s N N e x
    rw [he] at this
    exact this
  obtain ⟨a, b, hab⟩ := h.1
  refine ⟨fun sel hsel => ⟨central_involution _ (hcomm sel hsel),
      fun h3 => central_eq_one h3 _ (hcomm sel hsel)⟩,
    fun M sel hsel => invariant_const _ (hmap M sel hsel),
    fun M sel hsel hinj => hab ((invariant_injective _ hinj (hmap M sel hsel)).elim a b),
    fun sel hsel => hab ?_⟩
  have hfix : ∀ π : Equiv.Perm s.Ω, π (sel s) = sel s := by
    intro π
    obtain ⟨N, e, he⟩ := perm_aut h π
    have := hsel s s N N e
    rw [he] at this
    exact this.symm
  exact (invariant_point _ hfix).elim a b

/-- The same for rules natural only under identical histories, tested on `canon n`. -/
theorem native_selection_canon {n : ℕ} (hn : 2 ≤ n)
    (selR : ∀ s : System, Equiv.Perm s.Ω)
    (hR : ∀ s s' (e : Iso s s') x, selR s' (e.eΩ x) = e.eΩ (selR s x))
    (M : Type) (selM : ∀ s : System, s.Ω → M)
    (hM : ∀ s s' (e : Iso s s') x, selM s' (e.eΩ x) = selM s x)
    (selP : ∀ s : System, s.Ω) :
    (∀ a, selR (canon n) (selR (canon n) a) = a) ∧ (∀ a b, selM (canon n) a = selM (canon n) b) ∧
    ¬ (∀ s s' (e : Iso s s'), selP s' = e.eΩ (selP s)) := by
  refine ⟨central_involution _ fun π x => hR _ _ (canon_aut π) x,
    invariant_const _ fun π x => hM _ _ (canon_aut π) x, fun hP => ?_⟩
  have := invariant_point (selP (canon n)) fun π => (hP _ _ (canon_aut π)).symm
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := this.elim _ _
  simp at h01

/-! ## Criteria with exactly one solution -/

/-- **A unique solution of an invariant criterion is fixed.** -/
theorem unique_selection_fixed {α G : Type*} (act : G → α → α) (Φ : α → Prop)
    (hΦ : ∀ g a, Φ a → Φ (act g a)) {a : α} (ha : Φ a) (huniq : ∀ b, Φ b → b = a) (g : G) :
    act g a = a :=
  huniq _ (hΦ g a ha)

/-- **A condition that sees readouts.** On a model of the six, if a criterion Φ on readouts is
invariant under the eventual symmetries and has exactly one solution, that solution is constant:
it records nothing. -/
theorem readout_criterion {s : System} (h : P s) {M : Type} (Φ : (s.Ω → M) → Prop)
    (hΦ : ∀ N (e : EvIsoAt s s N N) q, Φ q → Φ (q ∘ e.eΩ)) {q : s.Ω → M} (hq : Φ q)
    (huniq : ∀ q', Φ q' → q' = q) (a b : s.Ω) : q a = q b := by
  classical
  refine invariant_const q (fun π x => ?_) a b
  obtain ⟨N, e, he⟩ := perm_aut h π
  have := huniq _ (hΦ N e q hq)
  rw [he] at this
  exact congrFun this x

/-- **A condition that sees references.** On a model of the six, a criterion on references that
is invariant under conjugation by the eventual symmetries and has exactly one solution selects an
involution. -/
theorem reference_criterion {s : System} (h : P s) (Φ : Equiv.Perm s.Ω → Prop)
    (hΦ : ∀ N (e : EvIsoAt s s N N) σ, Φ σ → Φ (e.eΩ.symm.trans (σ.trans e.eΩ)))
    {σ : Equiv.Perm s.Ω} (hσ : Φ σ) (huniq : ∀ σ', Φ σ' → σ' = σ) (a : s.Ω) : σ (σ a) = a := by
  classical
  refine central_involution σ (fun π x => ?_) a
  obtain ⟨N, e, he⟩ := perm_aut h π
  have := huniq _ (hΦ N e σ hσ)
  have hx := congrArg (fun τ : Equiv.Perm s.Ω => τ (e.eΩ x)) this
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hx
  have h1 : ∀ y, e.eΩ y = π y := fun y => congrFun he y
  rw [h1, h1] at hx
  exact hx.symm

/-! ## The finite-record obstruction -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two linear maps that agree on a set of records agree on its span. -/
theorem agree_on_span {S : Set V} {f g : V →ₗ[K] V} (h : Set.EqOn f g S) {v : V}
    (hv : v ∈ Submodule.span K S) : f v = g v :=
  LinearMap.eqOn_span h hv

/-- **Record-keeping maps have finitely many restrictions to a finite record set.** -/
theorem restrict_finite {S : Set V} (hS : S.Finite) :
    ((fun (f : V →ₗ[K] V) (x : S) => f x) '' {f | Set.MapsTo f S S}).Finite := by
  have : Finite S := hS.to_subtype
  refine (Set.Finite.pi (t := fun _ : S => S) fun _ => hS).subset ?_
  rintro _ ⟨f, hf, rfl⟩ x _
  exact hf x.2

/-- **Finitely many linear maps keep a finite spanning record set.** -/
theorem record_symmetries_finite {S : Set V} (hS : S.Finite) (hspan : Submodule.span K S = ⊤) :
    {f : V →ₗ[K] V | Set.MapsTo f S S}.Finite := by
  refine Set.Finite.of_finite_image (restrict_finite hS) fun f _ g _ hfg => ?_
  exact LinearMap.ext_on hspan fun x hx => congrFun hfg ⟨x, hx⟩

/-- **Infinite symmetry moves records.** Every infinite set of linear maps of a space spanned by
finitely many records contains a map that sends some record off the record set. -/
theorem infinite_group_moves_records {S : Set V} (hS : S.Finite)
    (hspan : Submodule.span K S = ⊤) {G : Set (V →ₗ[K] V)} (hG : G.Infinite) :
    ∃ f ∈ G, ∃ x ∈ S, f x ∉ S := by
  by_contra hno
  push Not at hno
  exact hG ((record_symmetries_finite hS hspan).subset fun f hf x hx => hno f hf x hx)

end ToE.NativeSelection
