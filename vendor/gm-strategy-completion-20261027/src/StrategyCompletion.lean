import Mathlib

/-! Faithful verification of the admitted GEN2I/J strategy-completion route.
The rank is the separately declared strategy rank, never the native M/X/E
burden. Source instance identification and full six-role certificates are
outside this module. See the pinned source map and SPEC.md.
-/
namespace GM.StrategyCompletion

universe u v t

def Stable {X : Type u} (R : X → X → Prop) (x : X) : Prop :=
  ∀ y, R x y → y = x

abbrev StableState {X : Type u} (R : X → X → Prop) := {x : X // Stable R x}
abbrev Reach {X : Type u} (R : X → X → Prop) := Relation.ReflTransGen R
def SymRel {X : Type u} (R : X → X → Prop) (x y : X) : Prop := R x y ∨ R y x

/-- Only the source's resolution data, not its conclusions.
The fixed-point/R-stability clause is deliberately separate below. -/
structure Strategy (X : Type u) (R : X → X → Prop) where
  Rank : Type v
  lt : Rank → Rank → Prop
  wellFounded : WellFounded lt
  measure : X → Rank
  f : X → X
  lawful : ∀ x, f x = x ∨ R x (f x)
  decrease : ∀ x, f x ≠ x → lt (measure (f x)) (measure x)

theorem value_path_invariant {X : Type u} {T : Type t} {R : X → X → Prop}
    (F : X → T) (hlocal : ∀ x y, R x y → F x = F y)
    {x y : X} (hpath : Reach R x y) : F x = F y := by
  induction hpath with
  | refl => rfl
  | tail _ hedge ih => exact ih.trans (hlocal _ _ hedge)

namespace Strategy

variable {X : Type u} {R : X → X → Prop} (D : Strategy.{u,v} X R)

/-- Finite termination is derived from well-founded rank, not assumed. -/
theorem exists_fixed_iterate (x : X) : ∃ n : Nat, D.f (D.f^[n] x) = D.f^[n] x := by
  classical
  refine (InvImage.wf D.measure D.wellFounded).induction
    (C := fun x : X => ∃ n : Nat, D.f (D.f^[n] x) = D.f^[n] x) x ?_
  intro x ih
  by_cases hx : D.f x = x
  · exact ⟨0, hx⟩
  · obtain ⟨n, hn⟩ := ih (D.f x) (D.decrease x hx)
    exact ⟨n + 1, hn⟩

theorem iterate_reachable (n : Nat) (x : X) : Reach R x (D.f^[n] x) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rcases D.lawful (D.f^[n] x) with hfixed | hedge
    · simpa only [Function.iterate_succ_apply', hfixed] using ih
    · simpa only [Function.iterate_succ_apply'] using ih.tail hedge

theorem iterate_of_fixed (x : X) (hx : D.f x = x) (n : Nat) : D.f^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hx]

theorem fixed_iterates_equal (x : X) (n m : Nat)
    (hn : D.f (D.f^[n] x) = D.f^[n] x)
    (hm : D.f (D.f^[m] x) = D.f^[m] x) : D.f^[n] x = D.f^[m] x := by
  calc
    D.f^[n] x = D.f^[m] (D.f^[n] x) := (D.iterate_of_fixed _ hn m).symm
    _ = D.f^[n] (D.f^[m] x) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm m n]
    _ = D.f^[m] x := D.iterate_of_fixed _ hm n

/-- One finite-iteration witness supplies the normal form and its evidence. -/
noncomputable def normal (x : X) : X :=
  D.f^[Classical.choose (D.exists_fixed_iterate x)] x

theorem normal_iterate (x : X) : ∃ n : Nat, D.normal x = D.f^[n] x :=
  ⟨Classical.choose (D.exists_fixed_iterate x), rfl⟩

theorem normal_fixed (x : X) : D.f (D.normal x) = D.normal x :=
  Classical.choose_spec (D.exists_fixed_iterate x)

theorem normal_reachable (x : X) : Reach R x (D.normal x) :=
  D.iterate_reachable _ x

theorem normal_eq_fixed_iterate (x : X) (n : Nat)
    (hn : D.f (D.f^[n] x) = D.f^[n] x) : D.normal x = D.f^[n] x :=
  D.fixed_iterates_equal x _ n (D.normal_fixed x) hn

theorem normal_of_fixed (x : X) (hx : D.f x = x) : D.normal x = x :=
  D.normal_eq_fixed_iterate x 0 hx

theorem normal_idempotent (x : X) : D.normal (D.normal x) = D.normal x :=
  D.normal_of_fixed _ (D.normal_fixed x)

theorem iterate_natural (g : X → X) (hcomm : ∀ x, D.f (g x) = g (D.f x))
    (n : Nat) (x : X) : D.f^[n] (g x) = g (D.f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hcomm]

/-- Applies to every declared source action commuting with f; no subgroup
is selected and no target-reader equivariance is silently inferred. -/
theorem normal_natural (g : X → X) (hcomm : ∀ x, D.f (g x) = g (D.f x))
    (x : X) : D.normal (g x) = g (D.normal x) := by
  obtain ⟨n, hn⟩ := D.normal_iterate x
  have heq : D.f^[n] (g x) = g (D.normal x) := by
    rw [D.iterate_natural g hcomm n x, ← hn]
  have hfixed : D.f (D.f^[n] (g x)) = D.f^[n] (g x) := by
    rw [heq, hcomm, D.normal_fixed x]
  exact (D.normal_eq_fixed_iterate (g x) n hfixed).trans heq

theorem fixed_of_stable (x : X) (hx : Stable R x) : D.f x = x := by
  rcases D.lawful x with hfixed | hedge
  · exact hfixed
  · exact hx _ hedge

variable (hfixed_stable : ∀ z, D.f z = z → Stable R z)
include hfixed_stable

theorem normal_stable (x : X) : Stable R (D.normal x) :=
  hfixed_stable _ (D.normal_fixed x)

theorem stable_map (g : X → X) (hcomm : ∀ x, D.f (g x) = g (D.f x))
    (x : X) (hx : Stable R x) : Stable R (g x) := by
  apply hfixed_stable
  rw [hcomm, D.fixed_of_stable x hx]

noncomputable def normalStable (x : X) : StableState R :=
  ⟨D.normal x, D.normal_stable hfixed_stable x⟩

theorem normalStable_eq (z : StableState R) : D.normalStable hfixed_stable z.val = z := by
  apply Subtype.ext
  exact D.normal_of_fixed z.val (D.fixed_of_stable z.val z.property)

variable {T : Type t} (P : StableState R → T)

noncomputable def target (x : X) : T := P (D.normalStable hfixed_stable x)

theorem target_on_stable (z : StableState R) : D.target hfixed_stable P z.val = P z :=
  congrArg P (D.normalStable_eq hfixed_stable z)

theorem target_replay (x : X) :
    D.target hfixed_stable P (D.normal x) = D.target hfixed_stable P x :=
  congrArg P (Subtype.ext (D.normal_idempotent x))

/-- GEN2J-1, including all finite lawful paths, not just the chosen strategy. -/
theorem local_iff_outcomes :
    (∀ x y, R x y → D.target hfixed_stable P x = D.target hfixed_stable P y) ↔
    (∀ (x : X) (z : StableState R), Reach R x z.val → P z = D.target hfixed_stable P x) := by
  constructor
  · intro hlocal x z hpath
    exact (D.target_on_stable hfixed_stable P z).symm.trans
      (value_path_invariant (D.target hfixed_stable P) hlocal hpath).symm
  · intro hout x y hedge
    exact (hout x (D.normalStable hfixed_stable y)
      ((Relation.ReflTransGen.single hedge).trans (D.normal_reachable y))).symm

theorem local_iff_pairwise :
    (∀ x y, R x y → D.target hfixed_stable P x = D.target hfixed_stable P y) ↔
    (∀ (x : X) (z w : StableState R), Reach R x z.val → Reach R x w.val → P z = P w) := by
  constructor
  · intro hlocal x z w hz hw
    have hout := (D.local_iff_outcomes hfixed_stable P).mp hlocal
    exact (hout x z hz).trans (hout x w hw).symm
  · intro hpairs
    apply (D.local_iff_outcomes hfixed_stable P).mpr
    intro x z hz
    exact hpairs x z (D.normalStable hfixed_stable x) hz (D.normal_reachable x)

theorem component_invariance
    (hlocal : ∀ x y, R x y → D.target hfixed_stable P x = D.target hfixed_stable P y)
    {x y : X} (hpath : Reach (SymRel R) x y) :
    D.target hfixed_stable P x = D.target hfixed_stable P y := by
  apply value_path_invariant (D.target hfixed_stable P) ?_ hpath
  intro a b hab
  rcases hab with hab | hba
  · exact hlocal a b hab
  · exact (hlocal b a hba).symm

theorem local_iff_global
    (connected : ∀ x y : X, Reach (SymRel R) x y) :
    (∀ x y, R x y → D.target hfixed_stable P x = D.target hfixed_stable P y) ↔
    (∀ x y, D.target hfixed_stable P x = D.target hfixed_stable P y) := by
  constructor
  · intro hlocal x y
    exact D.component_invariance hfixed_stable P hlocal (connected x y)
  · intro hglobal x y _
    exact hglobal x y

theorem global_image_unique [Nonempty X]
    (connected : ∀ x y : X, Reach (SymRel R) x y)
    (hlocal : ∀ x y, R x y → D.target hfixed_stable P x = D.target hfixed_stable P y) :
    ∃! value : T, ∃ x : X, D.target hfixed_stable P x = value := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨D.target hfixed_stable P x, ⟨x, rfl⟩, ?_⟩
  rintro value ⟨y, hy⟩
  exact hy.symm.trans ((D.local_iff_global hfixed_stable P connected).mp hlocal y x)

end Strategy

/-! The exact GEN2I-5 source witness, with its entire declared relation. -/
namespace SourceCycle

inductive Point | a | b | c deriving DecidableEq, Inhabited
open Point

instance : Fintype Point where
  elems := {a, b, c}
  complete := by intro x; cases x <;> simp

inductive Rel : Point → Point → Prop
  | ab : Rel a b
  | ba : Rel b a
  | ac : Rel a c
  | bc : Rel b c

def resolve (_ : Point) : Point := c
def rank : Point → Nat | a => 1 | b => 1 | c => 0

theorem stable_c : Stable Rel c := by
  intro y hy
  cases hy

theorem stable_iff_c (x : Point) : Stable Rel x ↔ x = c := by
  constructor
  · intro hx
    cases x with
    | a => cases hx b Rel.ab
    | b => cases hx a Rel.ba
    | c => rfl
  · intro hx
    exact hx ▸ stable_c

def data : Strategy Point Rel where
  Rank := Nat
  lt := Nat.lt
  wellFounded := Nat.lt_wfRel.wf
  measure := rank
  f := resolve
  lawful := by
    intro x
    cases x with
    | a => exact Or.inr Rel.ac
    | b => exact Or.inr Rel.bc
    | c => exact Or.inl rfl
  decrease := by
    intro x hx
    cases x <;> simp_all [resolve, rank]

theorem fixed_stable (x : Point) (hx : data.f x = x) : Stable Rel x := by
  change c = x at hx
  exact hx ▸ stable_c

theorem normal_eq_c (x : Point) : data.normal x = c :=
  data.normal_eq_fixed_iterate x 1 rfl

theorem finite_immediate_reach (x : Point) : Set.Finite {y : Point | Rel x y} :=
  Set.toFinite _

theorem connected (x y : Point) : Reach (SymRel Rel) x y := by
  have to_c : ∀ z : Point, Reach (SymRel Rel) z c := by
    intro z
    cases z with
    | a => exact .single (Or.inl Rel.ac)
    | b => exact .single (Or.inl Rel.bc)
    | c => exact .refl
  have from_c : ∀ z : Point, Reach (SymRel Rel) c z := by
    intro z
    cases z with
    | a => exact .single (Or.inr Rel.ac)
    | b => exact .single (Or.inr Rel.bc)
    | c => exact .refl
  exact (to_c x).trans (from_c y)

theorem target_eq_c {T : Type t} (P : StableState Rel → T) (x : Point) :
    data.target fixed_stable P x = P ⟨c, stable_c⟩ :=
  congrArg P (Subtype.ext (normal_eq_c x))

theorem all_targets_local {T : Type t} (P : StableState Rel → T) :
    ∀ x y, Rel x y → data.target fixed_stable P x = data.target fixed_stable P y := by
  intro x y _
  exact (target_eq_c P x).trans (target_eq_c P y).symm

/-- Quantification is over all relation automorphisms, not a chosen subgroup.
Fixing c or preserving resolve is proved, never stipulated in membership. -/
theorem automorphism_fixes_c (e : Point ≃ Point)
    (he : ∀ x y, Rel (e x) (e y) ↔ Rel x y) : e c = c := by
  apply (stable_iff_c (e c)).mp
  intro y hy
  have hpre : Rel c (e.symm y) := (he c (e.symm y)).mp (by simpa using hy)
  have hsame : e.symm y = c := stable_c _ hpre
  calc
    y = e (e.symm y) := (e.apply_symm_apply y).symm
    _ = e c := congrArg e hsame

theorem automorphism_natural (e : Point ≃ Point)
    (he : ∀ x y, Rel (e x) (e y) ↔ Rel x y) (x : Point) :
    data.f (e x) = e (data.f x) :=
  (automorphism_fixes_c e he).symm

def alternate : Point → Point | a => b | b => a | c => c
def orbit : Nat → Point | 0 => a | n + 1 => alternate (orbit n)

theorem orbit_not_c (n : Nat) : orbit n ≠ c := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => cases h : orbit n <;> simp_all [orbit, alternate]

theorem orbit_lawful (n : Nat) : Rel (orbit n) (orbit (n + 1)) := by
  cases h : orbit n with
  | a => simpa [orbit, alternate, h] using Rel.ab
  | b => simpa [orbit, alternate, h] using Rel.ba
  | c => exact False.elim (orbit_not_c n h)

theorem infinite_lawful_path : ∃ path : Nat → Point, ∀ n, Rel (path n) (path (n + 1)) :=
  ⟨orbit, orbit_lawful⟩

end SourceCycle
end GM.StrategyCompletion
