import IntegratedOriginalPhaseBirthSlice
import StrategyCompletion

/-!
# Five-edge retained-history instance and regression (Rob, 12:56 and 13:39)

Builds the source-relative five-edge interpretation accepted for specification
in GM's original-coherence thread (FIVE-EDGE-INTERPRETATION.md a758a891...,
five-edge-review.json: accepted for specification, proof_execution_authorized
false at that time; construction here is on Rob's 12:56 instruction). It uses
GM's own types unchanged: GM-Core v1.0 `Language`, `ValueLanguage`,
`originalBirthSlice` (Event = `JointReplay.LawfulCompletion`, Delta0 carrier
`LawfulTarget`) and GM's StrategyCompletion `Strategy` (fd7453fb...).

States root, left, right, join; five independent edge occurrences root-left,
root-right, left-join, right-join, root-join. Strategy f = constant join, rank
1 off join and 0 at join. Exposures are ordered occurrence lists retained from
the root. Induced: the list replays lawfully from root to z. Coherent: GEN2K
local target invariance, the retained endpoint is R-stable, and it equals the
normal target of the root. No predicate is `True` and none is vacuous
(`empty_not_coherent`).

The two retained histories root-left-join and root-right-join are lawful
NON-strategy histories (the strategy goes root to join directly, `hD`).

Result: one fixed corridor, two unequal complete lawful events, equal Delta0
values. Equivariance under the full automorphism class (classified as
identity or the branch swap) is proved for Selected, Induced and Coherent
(both directions), denotation, the StrategyCompletion target and the original
birth-slice target (`auto_birth_target`). Scope: this source-relative schema
interpretation only. Not the historical fixed corridor, not kappa/MXE
transport, not universal branching of GM.
-/

namespace KTSO.FiveEdge
open GM.StrategyCompletion
open GM.NativeCorridorFormation GM.NativeCorridorFormation.AtlasPrimitive
open GM.NativeCorridorFormation.JointTranslation

inductive St | root | left | right | join deriving DecidableEq, Inhabited
open St

instance : Fintype St where
  elems := {root, left, right, join}
  complete := by intro x; cases x <;> simp

/-- The five independently declared edge occurrences. -/
inductive Edge | rl | rr | lj | rj | rjn deriving DecidableEq
open Edge

def Edge.src : Edge → St
  | rl => root | rr => root | lj => left | rj => right | rjn => root
def Edge.tgt : Edge → St
  | rl => left | rr => right | lj => join | rj => join | rjn => join

/-- The source relation: an edge occurrence from x to y. -/
def Rel (x y : St) : Prop := ∃ e : Edge, e.src = x ∧ e.tgt = y

/-- Ordered occurrence list replays lawfully from x to y. -/
inductive Chains : St → List Edge → St → Prop
  | nil (x : St) : Chains x [] x
  | cons (e : Edge) (es : List Edge) (y : St) :
      Chains e.tgt es y → Chains e.src (e :: es) y

def endpoint : St → List Edge → St
  | x, [] => x
  | _, e :: es => endpoint e.tgt es

theorem chains_endpoint {x es y} (h : Chains x es y) : endpoint x es = y := by
  induction h with
  | nil => rfl
  | cons e es y _ ih => exact ih

/-! ## Strategy (GEN2K F0) -/

def rank : St → Nat | join => 0 | _ => 1

theorem join_stable : Stable Rel join := by
  rintro y ⟨e, he, _⟩; cases e <;> cases he

theorem stable_iff_join (x : St) : Stable Rel x ↔ x = join := by
  constructor
  · intro hx
    cases x with
    | root => exact absurd (hx join ⟨rjn, rfl, rfl⟩) (by decide)
    | left => exact absurd (hx join ⟨lj, rfl, rfl⟩) (by decide)
    | right => exact absurd (hx join ⟨rj, rfl, rfl⟩) (by decide)
    | join => rfl
  · rintro rfl; exact join_stable

def strat : Strategy St Rel where
  Rank := Nat
  lt := Nat.lt
  wellFounded := Nat.lt_wfRel.wf
  measure := rank
  f := fun _ => join
  lawful := by
    intro x
    cases x with
    | root => exact Or.inr ⟨rjn, rfl, rfl⟩
    | left => exact Or.inr ⟨lj, rfl, rfl⟩
    | right => exact Or.inr ⟨rj, rfl, rfl⟩
    | join => exact Or.inl rfl
  decrease := by
    intro x hx
    cases x <;> simp_all [rank]

theorem fixed_stable (x : St) (hx : strat.f x = x) : Stable Rel x := by
  change join = x at hx; exact hx ▸ join_stable

/-- Declared target: the selected stable state itself. -/
def P : StableState Rel → St := Subtype.val

noncomputable def tgtv (x : St) : St := strat.target fixed_stable P x

theorem tgtv_eq (x : St) : tgtv x = join := by
  change strat.normal x = join
  exact (strat.normal_eq_fixed_iterate x 1 rfl).trans rfl

theorem local_invariance : ∀ x y, Rel x y → tgtv x = tgtv y := by
  intro x y _; rw [tgtv_eq, tgtv_eq]

theorem finite_reach (x : St) : Set.Finite {y : St | Rel x y} := Set.toFinite _

theorem connected (x y : St) : Reach (SymRel Rel) x y := by
  have to_j : ∀ z, Reach (SymRel Rel) z join := by
    intro z; cases z with
    | root => exact .single (Or.inl ⟨rjn, rfl, rfl⟩)
    | left => exact .single (Or.inl ⟨lj, rfl, rfl⟩)
    | right => exact .single (Or.inl ⟨rj, rfl, rfl⟩)
    | join => exact .refl
  have from_j : ∀ z, Reach (SymRel Rel) join z := by
    intro z; cases z with
    | root => exact .single (Or.inr ⟨rjn, rfl, rfl⟩)
    | left => exact .single (Or.inr ⟨lj, rfl, rfl⟩)
    | right => exact .single (Or.inr ⟨rj, rfl, rfl⟩)
    | join => exact .refl
  exact (to_j x).trans (from_j y)

/-- Root is the source origin: no occurrence enters it. -/
theorem root_origin : ∀ x, ¬ Rel x root := by
  rintro x ⟨e, _, he⟩; cases e <;> cases he

/-! ## GM-Core original Language interpretation, one fixed context

Provenance retains the complete declared source package: the root, the edge
occurrences with their endpoints, and the relation they generate. -/

structure SourcePackage where
  origin : St
  src : Edge → St
  tgt : Edge → St

def source : SourcePackage := ⟨root, Edge.src, Edge.tgt⟩

def L : Language Unit (fun _ => St) where
  Provenance _ := {p : SourcePackage // p = source}
  Phase _ := (∀ x, ¬ Rel x root) ∧ Stable Rel join
  Omega _ := Nonempty St
  A _ := ∀ x, Set.Finite {y : St | Rel x y}
  R _ := ∀ x y, Reach (SymRel Rel) x y
  F _ := ∀ x, strat.f x = x ∨ Rel x (strat.f x)
  Selected _ z := strat.f z = z
  Exposure _ _ := List Edge
  Induced _ z e := Chains root e z
  Coherent _ _ e := (∀ x y, Rel x y → tgtv x = tgtv y) ∧
    Stable Rel (endpoint root e) ∧ endpoint root e = tgtv root

/-- The relation is recoverable from the retained provenance. -/
theorem provenance_recovers (p : L.Provenance ()) (x y : St) :
    Rel x y ↔ ∃ e, p.val.src e = x ∧ p.val.tgt e = y := by
  rw [p.property]; rfl

def pr : L.Provenance () := ⟨source, rfl⟩
theorem ph : L.Phase () := ⟨root_origin, join_stable⟩
theorem ad : L.Admitted () := ⟨⟨root⟩, finite_reach, connected, strat.lawful⟩

def N : L.ValueLanguage () where
  NativeValue _ := St
  canonical z _ := z
  denote _ e _ _ := endpoint root e
  induced_denotes _ _ _ i := chains_endpoint i
  unique _ _ hz hw := hz.symm.trans hw

theorem join_selected : L.Selected () join := rfl

theorem selected_iff (z : St) : L.Selected () z ↔ z = join :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Coherence is not vacuous: the empty history is not coherent. -/
theorem empty_not_coherent : ¬ L.Coherent () join [] := by
  rintro ⟨_, hs, _⟩
  exact absurd ((stable_iff_join root).mp hs) (by decide)

/-- The two lawful NON-strategy histories and the strategy's direct one. -/
def hL : List Edge := [rl, lj]
def hR : List Edge := [rr, rj]
def hD : List Edge := [rjn]

/-- Each retained history leaves the root to a state other than the
strategy's successor of the root, so neither is the strategy trajectory. -/
theorem hL_nonstrategy : (hL.head?.map Edge.tgt) ≠ some (strat.f root) := by
  change some left ≠ some join; decide
theorem hR_nonstrategy : (hR.head?.map Edge.tgt) ≠ some (strat.f root) := by
  change some right ≠ some join; decide

theorem hL_induced : L.Induced () join hL :=
  Chains.cons rl [lj] join (Chains.cons lj [] join (Chains.nil join))
theorem hR_induced : L.Induced () join hR :=
  Chains.cons rr [rj] join (Chains.cons rj [] join (Chains.nil join))
theorem hD_induced : L.Induced () join hD :=
  Chains.cons rjn [] join (Chains.nil join)

theorem coherent_of_induced {e} (i : L.Induced () join e) : L.Coherent () join e := by
  refine ⟨local_invariance, ?_, ?_⟩
  · rw [chains_endpoint i]; exact join_stable
  · rw [chains_endpoint i, tgtv_eq]

/-- The two complete lawful events in the same fixed corridor. -/
noncomputable def evL := L.birthEvent () pr ph ad N join hL join_selected hL_induced
  (coherent_of_induced hL_induced)
noncomputable def evR := L.birthEvent () pr ph ad N join hR join_selected hR_induced
  (coherent_of_induced hR_induced)

/-- The complete events differ, through their retained raw histories. -/
theorem events_unequal : evL ≠ evR := by
  intro h
  have := congrArg (fun w => forget w.val) h
  simp only [evL, evR] at this
  have h2 : hL = hR := eq_of_heq (Sigma.mk.inj this).2
  exact absurd h2 (by decide)

/-- Their Delta0 values (GM's birth-slice target) are equal. -/
theorem deltaZero_equal :
    (L.originalBirthSlice () pr ph ad N).target evL =
      (L.originalBirthSlice () pr ph ad N).target evR :=
  Subtype.ext (NativeTarget.target_eq_of_selected_eq _ _ _ rfl)

/-! ## Full automorphism class and equivariance

An automorphism is a state bijection preserving the relation both ways with an
edge-occurrence bijection compatible with endpoints. Every such pair is
quantified; the class is then classified as identity or the branch swap. -/

structure Auto where
  σ : St ≃ St
  τ : Edge ≃ Edge
  rel : ∀ x y, Rel (σ x) (σ y) ↔ Rel x y
  src : ∀ e, (τ e).src = σ e.src
  tgt : ∀ e, (τ e).tgt = σ e.tgt

def Auto.symm (g : Auto) : Auto where
  σ := g.σ.symm
  τ := g.τ.symm
  rel x y := by
    have := g.rel (g.σ.symm x) (g.σ.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  src e := by
    have := g.src (g.τ.symm e)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]
  tgt e := by
    have := g.tgt (g.τ.symm e)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]

theorem automorphism_fixes_join (σ : St ≃ St) (hσ : ∀ x y, Rel (σ x) (σ y) ↔ Rel x y) :
    σ join = join := by
  apply (stable_iff_join (σ join)).mp
  intro y hy
  have hpre : Rel join (σ.symm y) := (hσ join (σ.symm y)).mp (by simpa using hy)
  have hs : σ.symm y = join := join_stable _ hpre
  calc y = σ (σ.symm y) := (σ.apply_symm_apply y).symm
    _ = σ join := congrArg σ hs

theorem auto_fixes_root (g : Auto) : g.σ root = root := by
  by_contra hne
  have hin : ∃ x, Rel x (g.σ root) := by
    revert hne; cases g.σ root with
    | root => intro h; exact absurd rfl h
    | left => intro _; exact ⟨root, rl, rfl, rfl⟩
    | right => intro _; exact ⟨root, rr, rfl, rfl⟩
    | join => intro _; exact ⟨root, rjn, rfl, rfl⟩
  obtain ⟨x, hx⟩ := hin
  have : Rel (g.σ.symm x) root :=
    (g.rel (g.σ.symm x) root).mp (by simpa using hx)
  exact root_origin _ this

/-- The strategy commutes with every automorphism. -/
theorem strategy_natural (g : Auto) (x : St) : strat.f (g.σ x) = g.σ (strat.f x) :=
  (automorphism_fixes_join g.σ g.rel).symm

/-- Path action on arbitrary lists: endpoints transform equivariantly. -/
theorem auto_endpoint (g : Auto) (x : St) (es : List Edge) :
    endpoint (g.σ x) (es.map g.τ) = g.σ (endpoint x es) := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, endpoint, g.tgt]; exact ih e.tgt

theorem auto_chains (g : Auto) {x es y} (h : Chains x es y) :
    Chains (g.σ x) (es.map g.τ) (g.σ y) := by
  induction h with
  | nil x => exact Chains.nil _
  | cons e es y _ ih =>
    rw [← g.src]; refine Chains.cons (g.τ e) _ _ ?_; rw [g.tgt]; exact ih

theorem stable_auto (g : Auto) (x : St) : Stable Rel (g.σ x) ↔ Stable Rel x := by
  rw [stable_iff_join, stable_iff_join]
  constructor
  · intro h; apply g.σ.injective; rw [h, automorphism_fixes_join g.σ g.rel]
  · rintro rfl; exact automorphism_fixes_join g.σ g.rel

/-- Selected is equivariant. -/
theorem auto_selected (g : Auto) (z : St) : L.Selected () (g.σ z) ↔ L.Selected () z := by
  rw [selected_iff, selected_iff]; rw [← stable_iff_join, ← stable_iff_join, stable_auto]

/-- Induced is equivariant, both directions. -/
theorem auto_induced (g : Auto) (z : St) (e : List Edge) :
    L.Induced () (g.σ z) (e.map g.τ) ↔ L.Induced () z e := by
  constructor
  · intro h
    have := auto_chains g.symm h
    simp only [List.map_map] at this
    have hc : (g.symm.τ ∘ g.τ) = id := funext fun e => g.τ.symm_apply_apply e
    rw [hc, List.map_id] at this
    have hr : g.symm.σ root = root := auto_fixes_root g.symm
    rw [hr] at this
    have h3 : Chains root e z := by simpa [Auto.symm] using this
    exact h3
  · intro h
    have := auto_chains g h
    rwa [auto_fixes_root g] at this

/-- Coherent is equivariant, both directions. -/
theorem auto_coherent (g : Auto) (z : St) (e : List Edge) :
    L.Coherent () (g.σ z) (e.map g.τ) ↔ L.Coherent () z e := by
  have he : endpoint root (e.map g.τ) = g.σ (endpoint root e) := by
    rw [← auto_endpoint g root e, auto_fixes_root g]
  have hj := automorphism_fixes_join g.σ g.rel
  simp only [L, he, stable_auto, tgtv_eq]
  constructor
  · rintro ⟨hl, hs, heq⟩
    refine ⟨hl, hs, g.σ.injective (heq.trans hj.symm)⟩
  · rintro ⟨hl, hs, heq⟩
    refine ⟨hl, hs, by rw [heq, hj]⟩

/-- Exposure denotation is equivariant. Canonical-value equivariance is
definitional (`N.canonical` returns the selected state); the original
birth-slice target equation is `auto_birth_target`. -/
theorem auto_denote (g : Auto) (e : List Edge) :
    endpoint root (e.map g.τ) = g.σ (endpoint root e) := by
  rw [← auto_endpoint g root e, auto_fixes_root g]

/-- StrategyCompletion target equivariance. -/
theorem auto_target (g : Auto) (x : St) : tgtv (g.σ x) = g.σ (tgtv x) := by
  rw [tgtv_eq, tgtv_eq, automorphism_fixes_join g.σ g.rel]

/-- Original birth-slice Delta0 target equivariance (review r25, A1.1): for any
automorphism and any complete lawful occurrence, the transported event's GM
`LawfulTarget` value has both components transformed by sigma. -/
theorem auto_birth_target (g : Auto) (z : St) (e : List Edge)
    (s : L.Selected () z) (i : L.Induced () z e) (co : L.Coherent () z e) :
    ((L.originalBirthSlice () pr ph ad N).target
      (L.birthEvent () pr ph ad N (g.σ z) (e.map g.τ)
        ((auto_selected g z).mpr s) ((auto_induced g z e).mpr i)
        ((auto_coherent g z e).mpr co))).val =
      ⟨g.σ z, g.σ (N.denote z e s i)⟩ :=
  Sigma.ext rfl (heq_of_eq (auto_denote g e))

/-- Classification: the state part is the identity or the branch swap. -/
def swapS : St → St | left => right | right => left | x => x

theorem auto_classification (g : Auto) : (∀ x, g.σ x = x) ∨ (∀ x, g.σ x = swapS x) := by
  have hr := auto_fixes_root g
  have hj := automorphism_fixes_join g.σ g.rel
  have hl : g.σ left = left ∨ g.σ left = right := by
    cases h : g.σ left with
    | left => exact Or.inl rfl
    | right => exact Or.inr rfl
    | root => exact absurd (g.σ.injective (h.trans hr.symm)) (by decide)
    | join => exact absurd (g.σ.injective (h.trans hj.symm)) (by decide)
  have hrt : g.σ right = right ∨ g.σ right = left := by
    cases h : g.σ right with
    | right => exact Or.inl rfl
    | left => exact Or.inr rfl
    | root => exact absurd (g.σ.injective (h.trans hr.symm)) (by decide)
    | join => exact absurd (g.σ.injective (h.trans hj.symm)) (by decide)
  rcases hl with hl | hl
  · left; intro x; cases x
    · exact hr
    · exact hl
    · rcases hrt with h | h
      · exact h
      · exact absurd (g.σ.injective (h.trans hl.symm)) (by decide)
    · exact hj
  · right; intro x; cases x
    · exact hr
    · exact hl
    · rcases hrt with h | h
      · exact absurd (g.σ.injective (h.trans hl.symm)) (by decide)
      · exact h
    · exact hj

/-- The edge part is determined by the state part (one occurrence per ordered
endpoint pair). -/
theorem edge_determined (e e' : Edge) (hs : e.src = e'.src) (ht : e.tgt = e'.tgt) : e = e' := by
  cases e <;> cases e' <;> first | rfl | (simp [Edge.src, Edge.tgt] at hs ht)

/-- The branch swap is in the class and exchanges the two histories. -/
def swapE : Edge → Edge | rl => rr | rr => rl | lj => rj | rj => lj | rjn => rjn

theorem swap_src (e : Edge) : (swapE e).src = swapS e.src := by cases e <;> rfl
theorem swap_tgt (e : Edge) : (swapE e).tgt = swapS e.tgt := by cases e <;> rfl

def swapAuto : Auto where
  σ := ⟨swapS, swapS, fun x => by cases x <;> rfl, fun x => by cases x <;> rfl⟩
  τ := ⟨swapE, swapE, fun e => by cases e <;> rfl, fun e => by cases e <;> rfl⟩
  rel := by
    intro x y; constructor
    · rintro ⟨e, he1, he2⟩
      refine ⟨swapE e, ?_, ?_⟩
      · cases e <;> cases x <;> simp_all [swapE, swapS, Edge.src]
      · cases e <;> cases y <;> simp_all [swapE, swapS, Edge.tgt]
    · rintro ⟨e, he1, he2⟩
      refine ⟨swapE e, ?_, ?_⟩
      · cases e <;> cases x <;> simp_all [swapE, swapS, Edge.src]
      · cases e <;> cases y <;> simp_all [swapE, swapS, Edge.tgt]
  src := swap_src
  tgt := swap_tgt

theorem swap_exchanges : hL.map swapE = hR ∧ hR.map swapE = hL ∧ hL ≠ hR := by decide

/-! ## Regression statement: five-edge interpretation only

A standing regression against any claim that GM's source conditions force
universal event uniqueness. Within the declared five-edge retained-history
interpretation it records, in one fixed corridor: the selected point, both
histories induced and coherent (so both events are complete lawful GM
`JointReplay.LawfulCompletion` inhabitants built by `birthEvent`), the same
corridor for both events, distinct histories, distinct events, and identical
original Delta0 values. It does NOT settle the historical corridor (certificate
c83eb629..., classified as insufficient source information, 20 Dec 2026) and
makes no physical, kappa/MXE or universal-branching claim. -/
theorem five_edge_regression :
    L.Selected () join ∧
    L.Induced () join hL ∧ L.Coherent () join hL ∧
    L.Induced () join hR ∧ L.Coherent () join hR ∧
    ((L.originalBirthSlice () pr ph ad N).source evL).val =
      ((L.originalBirthSlice () pr ph ad N).source evR).val ∧
    hL ≠ hR ∧ evL ≠ evR ∧
    (L.originalBirthSlice () pr ph ad N).target evL =
      (L.originalBirthSlice () pr ph ad N).target evR :=
  ⟨join_selected, hL_induced, coherent_of_induced hL_induced, hR_induced,
   coherent_of_induced hR_induced, rfl, by decide, events_unequal, deltaZero_equal⟩

end KTSO.FiveEdge
