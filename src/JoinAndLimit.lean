import Mathlib
import CompatibilityLevels
import ArenaTyping
import CarrierDistinctions
import FutureQuotient
import SpineJoin

/-!
# Joining, closure and the many-copy limit do not make R, C and F equivalent

Owner's question 3: do joining, closure or the passage to a limit produce an emergent
equivalence between the dynamical roles R, C, F without a coarsening imposed by hand? Roles are
read natively throughout: the carrier occupations `occE` (`M1FromCarrier`) of the joined
relation, the arena `sameMarks` of the joined frame, flip sets and native automorphisms as in
`CompatibilityLevels`.

## 1. Joining (`s ⊕ t`, `CarrierDistinctions.join`)

* `join_snapshot`: the snapshot of the repository's join is `sj`, the disjoint sum.
* `sj_R`, `sj_A`, `sj_C`, `sj_F`, `code_join`: each role of the join holds iff it holds on both
  parts; E holds iff it holds on either. So the code of a join is the **union** of the parts'
  codes, mode by mode (the Fock rule of `CarrierComposes`, here derived for the native snapshot).
* `sameMarks_sj`: the joined arena restricted to joins is the product of the parts' arenas.
* `flipSet_join_left`: **masking**. A move of one part flips on the join exactly the modes it
  flips on the part that the other part leaves unoccupied: `flip(r, q) \ code(r')`.
* `join_native_fix`: the joined frame is a standard frame, so every native automorphism of the
  joined arena fixes R, C, F and exchanges none (`NativeAut.fix_dynamical`).
* `relabel`, `swap_join`, `swap_join_trivial`: exchanging the parts is a relabelling, a native
  automorphism acting as the **identity** on the five modes. Joining adds symmetries of the
  parts, never of the roles.

## 2. Many copies and the limit (`nj`, index type `ι`: `Fin n`, or `ℕ` for G∞)

* `nj_R`, `nj_C`, `nj_F`, `sameMarks_nj`, `occ_nj`: R, C, F of the `ι`-fold join are the
  conjunctions over copies; the arena is the product arena.
* `flipSet_nj_update`: a move of copy `k` flips on the join the modes it flips on copy `k` that
  every other copy leaves unoccupied; `flipSet_nj_completed`: against completed copies the flip
  set is the copy's own.
* `joinMoveCompatible_iff_fine`: **for every nonempty `ι` (any `n`, and `ι = ℕ`) the
  compatibility algebra of the join-restricted arena is the one-copy algebra**, the fine
  splitting `u(2) ⊕ u(1)³`; `fullJoinMoveCompatible_iff_fine`: the same for the full joined frame
  (cross-registrations allowed). The algebra on the five modes does not change with `n`.
* `nj_native_fix`, `copyPerm_nj`: native automorphisms of the joined frame fix R, C, F; permuting
  copies is one of them, acting trivially on the modes.
* `bool_frame_flips_in_G2` (kernel `decide` over all 256 pairs, `parity_kernel`): on the
  two-point frame a single copy's moves flip only the even sets `G2`; `two_copy_singletons`:
  with two copies `{R}`, `{C}`, `{F}` all occur (masking). The flip **group** grows from order 4
  to order 8 at `n = 2` and is then constant; the compatibility algebra does not move.
* `avgConj_delta0`, `limit_channel_vacuous`: a mixture whose weights concentrate on the empty
  flip is the identity channel and constrains nothing (it admits a generator mixing every pair,
  so M1 is lost with the role distinction).

Computed, not proved (Python, uniform weight on ordered pairs of join registrations with the
same marks, 2×2, 2×3 and 3×3 copies, `n` up to 40): the fraction of join moves flipping each of
R, C, F tends to 0 for every role, so the move-count mixture tends to the vacuous identity
channel above; but the **ratios** diverge (2×2: R/C = 1.7, 2.1, 16.7, 7.6·10⁴ and
F/C = 1.3, 2.6, 488, 6.7·10¹⁰ at n = 1, 2, 10, 40). The per-copy statistics separate the roles
more sharply as `n` grows (F ≫ R ≫ C: C, which "breaks first", is almost always already
occupied somewhere and so almost never flips). No limit makes them equal except the limit in
which nothing flips.

## 3. Closure as a quotient (`FutureQuotient`)

* `gauge_preserves_observable`: a re-presentation commuting with the step and preserving the
  readout preserves every observable constant on future-equivalence classes.
* `quotient_gauge_fixes_roles`, `readout_gauge_fixes_roles`: if the occupations are functions of
  the readout (or of the future profile), a re-presentation that permutes them is a native
  automorphism (with identity action on snapshots) and so fixes R, C, F. The native observables
  distinguishing them (`nec_C_not_R_F`, the F restriction observable
  `ArenaTyping.restrictPoss_F_invisible_iff`) are functions of the occupations and are kept.
* `arenaReadout_gauge_fixes_roles`: even when the readout records only the arena (the marks in
  use), a bijective re-presentation permuting occupations is native and fixes R, C, F.
* `constant_readout_trivial`: only a readout recording nothing frees them: every map is then a
  gauge, the recipient is a point, and R is not a function of the readout. That readout is
  chosen, not native, and erases every distinction, not just R/C/F.

## 4. Where R ↔ C becomes a symmetry (`SpineJoin`)

* Snapshot arena (`sameMarks`), any frame, any join: transposition is not native
  (`CompatibilityLevels.transpose_not_native`); no symmetry exchanges R and C.
* Closure feasibility set K (doubly stochastic, `SpineJoin.K`): `closure_transpose`:
  transposition preserves K and exchanges R and C on supports; `closure_R_iff_C`: on K, R and C
  are **the same predicate** (both say "permutation matrix"); `closure_F`: F holds on all of K.
  So at closure R ↔ C is a symmetry (indeed an identity) and F is frozen, as in
  `RoleTyping.F_arena_symmetric`. `closure_F_not_R`: no self-map of K carries F's occupation to
  R's, with or without particle–hole exchange: F does not join R and C (no S₃).
* Spine zeros (completed registrations, `SpineJoin.unique_zero_is_completed`):
  `completed_frozen`: R, C, F all hold, all three occupations vanish, every permutation of them is
  a symmetry vacuously (the L4a level of `CompatibilityLevels`, which also loses M1).

## Verdict

None of joining, the many-copy limit or closure produces an emergent R/C/F equivalence on the
native arena. Joining and copy permutation act trivially on the roles; native automorphisms of
every joined frame fix R, C, F; the compatibility algebra is `u(2) ⊕ u(1)³` for every number of
copies including infinitely many; the per-copy flip statistics separate the roles more sharply
with `n` (computed). A quotient re-presentation can permute the roles only if the readout forgets
the arena (a chosen, total coarsening). R ↔ C becomes a symmetry exactly at the closure set K
(where R and C coincide, F frozen); full S₃ appears only at the completed/spine-zero level, where
all three roles are frozen and the symmetry is vacuous.
-/

namespace ToE.JoinAndLimit

open Matrix
open ToE.SixConditions ToE.ParticleHole ToE.M1FromCarrier ToE.CompatibilityLevels
  ToE.DegenerateGenerator

/-! ## 1. The binary join of two snapshots -/

section Binary

variable {Ω Λ Ω' Λ' : Type}

/-- The snapshot of a join: the disjoint sum of the two registrations, with no
cross-registration. -/
def sj (r : Ω → Λ → Prop) (r' : Ω' → Λ' → Prop) : Ω ⊕ Ω' → Λ ⊕ Λ' → Prop
  | .inl x, .inl l => r x l
  | .inr y, .inr k => r' y k
  | _, _ => False

/-- `sj` is the snapshot of the repository's join `CarrierDistinctions.join`. -/
theorem join_snapshot (s₁ s₂ : System) (t : ℕ) :
    (fun x l => (ToE.CarrierDistinctions.join s₁ s₂).reg x l t) =
      sj (fun x l => s₁.reg x l t) (fun x l => s₂.reg x l t) := by
  funext x l
  cases x <;> cases l <;> rfl

variable (r : Ω → Λ → Prop) (r' : Ω' → Λ' → Prop)

theorem sj_R : snapR (sj r r') ↔ snapR r ∧ snapR r' := by
  constructor
  · intro h
    exact ⟨fun x y l hx hy => Sum.inl_injective (h (.inl x) (.inl y) (.inl l) hx hy),
      fun x y l hx hy => Sum.inr_injective (h (.inr x) (.inr y) (.inr l) hx hy)⟩
  · rintro ⟨h₁, h₂⟩ (x | x) (y | y) (l | l) hx hy <;> simp only [sj] at hx hy
    · exact congrArg _ (h₁ x y l hx hy)
    · exact congrArg _ (h₂ x y l hx hy)

theorem sj_C : snapC (sj r r') ↔ snapC r ∧ snapC r' := by
  constructor
  · intro h
    exact ⟨fun x l m hl hm => Sum.inl_injective (h (.inl x) (.inl l) (.inl m) hl hm),
      fun x l m hl hm => Sum.inr_injective (h (.inr x) (.inr l) (.inr m) hl hm)⟩
  · rintro ⟨h₁, h₂⟩ (x | x) (l | l) (m | m) hl hm <;> simp only [sj] at hl hm
    · exact congrArg _ (h₁ x l m hl hm)
    · exact congrArg _ (h₂ x l m hl hm)

theorem sj_F : snapF (sj r r') ↔ snapF r ∧ snapF r' := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · obtain ⟨l | l, hl⟩ := h (.inl x)
      · exact ⟨l, hl⟩
      · exact hl.elim
    · obtain ⟨l | l, hl⟩ := h (.inr x)
      · exact hl.elim
      · exact ⟨l, hl⟩
  · rintro ⟨h₁, h₂⟩ (x | x)
    · obtain ⟨l, hl⟩ := h₁ x; exact ⟨.inl l, hl⟩
    · obtain ⟨l, hl⟩ := h₂ x; exact ⟨.inr l, hl⟩

theorem sj_A : snapA (sj r r') ↔ snapA r ∧ snapA r' := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨⟨L.filterMap Sum.getLeft?, fun x l hx => ?_⟩,
      ⟨L.filterMap Sum.getRight?, fun x l hx => ?_⟩⟩
    · exact List.mem_filterMap.2 ⟨.inl l, hL (.inl x) (.inl l) hx, rfl⟩
    · exact List.mem_filterMap.2 ⟨.inr l, hL (.inr x) (.inr l) hx, rfl⟩
  · rintro ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩
    refine ⟨L₁.map .inl ++ L₂.map .inr, ?_⟩
    rintro (x | x) (l | l) h <;> simp only [sj] at h
    · exact List.mem_append_left _ (List.mem_map_of_mem (h₁ x l h))
    · exact List.mem_append_right _ (List.mem_map_of_mem (h₂ x l h))

/-- **Role occupations of a join.** Every carrier mode of `s ⊕ t` is occupied exactly when it is
occupied in one of the parts: E by `∨` of existence, R, A, C, F because each fails on the join
exactly when it fails on a part. The code of a join is the union of the codes. -/
theorem code_join :
    code (occE (Ω ⊕ Ω') (Λ ⊕ Λ')) (sj r r') = code (occE Ω Λ) r ∪ code (occE Ω' Λ') r' := by
  ext i
  rw [Finset.mem_union, mem_code, mem_code, mem_code]
  fin_cases i <;> simp [occE, sj_R, sj_A, sj_C, sj_F, nonempty_sum] <;> tauto

theorem sj_used_inl (s : Ω → Λ → Prop) (s' : Ω' → Λ' → Prop) (l : Λ) :
    (∃ x, sj s s' x (.inl l)) ↔ ∃ x, s x l :=
  ⟨fun ⟨x, hx⟩ => by
    rcases x with x | x
    · exact ⟨x, hx⟩
    · exact hx.elim, fun ⟨x, hx⟩ => ⟨.inl x, hx⟩⟩

theorem sj_used_inr (s : Ω → Λ → Prop) (s' : Ω' → Λ' → Prop) (k : Λ') :
    (∃ x, sj s s' x (.inr k)) ↔ ∃ y, s' y k :=
  ⟨fun ⟨x, hx⟩ => by
    rcases x with x | x
    · exact hx.elim
    · exact ⟨x, hx⟩, fun ⟨y, hy⟩ => ⟨.inr y, hy⟩⟩

/-- The arena of a join is the product of the arenas. -/
theorem sameMarks_sj (q : Ω → Λ → Prop) (q' : Ω' → Λ' → Prop) :
    sameMarks (sj r r') (sj q q') ↔ sameMarks r q ∧ sameMarks r' q' := by
  constructor
  · intro h
    refine ⟨fun l => ?_, fun k => ?_⟩
    · have := h (.inl l); rwa [sj_used_inl, sj_used_inl] at this
    · have := h (.inr k); rwa [sj_used_inr, sj_used_inr] at this
  · rintro ⟨h₁, h₂⟩ (l | k)
    · rw [sj_used_inl, sj_used_inl]; exact h₁ l
    · rw [sj_used_inr, sj_used_inr]; exact h₂ k

/-- **Masking.** A move of one part, the other part held fixed, flips on the join exactly the
modes it flips on the part and that the other part leaves unoccupied. -/
theorem flipSet_join_left (q : Ω → Λ → Prop) :
    flipSet (occE (Ω ⊕ Ω') (Λ ⊕ Λ')) (sj r r') (sj q r') =
      flipSet (occE Ω Λ) r q \ code (occE Ω' Λ') r' := by
  ext i
  have e : ∀ s, i ∈ code (occE (Ω ⊕ Ω') (Λ ⊕ Λ')) (sj s r') ↔
      i ∈ code (occE Ω Λ) s ∨ i ∈ code (occE Ω' Λ') r' := fun s => by
    rw [code_join, Finset.mem_union]
  rw [flipSet, Finset.mem_symmDiff, e, e, Finset.mem_sdiff, flipSet, Finset.mem_symmDiff]
  tauto

/-- The joined frame is a standard frame, so every native automorphism of the joined arena
fixes R, C and F and exchanges none of them. -/
theorem join_native_fix (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (A : NativeAut (Ω ⊕ Ω') (Λ ⊕ Λ')) :
    ∀ i, tRole i = .dynamical → A.p i = i ∧ A.c i = false := by
  obtain ⟨a, b, hab⟩ := hO
  exact A.fix_dynamical ⟨.inl a, .inl b, fun e => hab (Sum.inl_injective e)⟩ (.inl l) (.inl m)
    (fun e => hlm (Sum.inl_injective e))

end Binary

/-! ## 2. Relabellings, and the exchange of parts -/

section Relabel

variable {Ω Λ : Type}

/-- The relabelled snapshot. -/
def rel (eΩ : Equiv.Perm Ω) (eΛ : Equiv.Perm Λ) (r : Ω → Λ → Prop) : Ω → Λ → Prop :=
  fun x l => r (eΩ x) (eΛ l)

variable (eΩ : Equiv.Perm Ω) (eΛ : Equiv.Perm Λ) (r : Ω → Λ → Prop)

theorem rel_symm_rel : rel eΩ.symm eΛ.symm (rel eΩ eΛ r) = r := by
  funext x l; simp [rel]

theorem rel_rel_symm : rel eΩ eΛ (rel eΩ.symm eΛ.symm r) = r := by
  funext x l; simp [rel]

theorem rel_R : snapR (rel eΩ eΛ r) ↔ snapR r := by
  constructor
  · intro h x y l hx hy
    have := h (eΩ.symm x) (eΩ.symm y) (eΛ.symm l) (by simpa [rel] using hx)
      (by simpa [rel] using hy)
    exact eΩ.symm.injective this
  · intro h x y l hx hy
    exact eΩ.injective (h _ _ _ hx hy)

theorem rel_C : snapC (rel eΩ eΛ r) ↔ snapC r := by
  constructor
  · intro h x l m hl hm
    have := h (eΩ.symm x) (eΛ.symm l) (eΛ.symm m) (by simpa [rel] using hl)
      (by simpa [rel] using hm)
    exact eΛ.symm.injective this
  · intro h x l m hl hm
    exact eΛ.injective (h _ _ _ hl hm)

theorem rel_F : snapF (rel eΩ eΛ r) ↔ snapF r := by
  constructor
  · intro h x
    obtain ⟨l, hl⟩ := h (eΩ.symm x)
    exact ⟨eΛ l, by simpa [rel] using hl⟩
  · intro h x
    obtain ⟨l, hl⟩ := h (eΩ x)
    exact ⟨eΛ.symm l, by simpa [rel] using hl⟩

theorem rel_A : snapA (rel eΩ eΛ r) ↔ snapA r := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.map eΛ, fun x l hx => List.mem_map.2 ⟨eΛ.symm l, ?_, by simp⟩⟩
    exact hL (eΩ.symm x) (eΛ.symm l) (by simpa [rel] using hx)
  · rintro ⟨L, hL⟩
    exact ⟨L.map eΛ.symm, fun x l hx => List.mem_map.2 ⟨eΛ l, hL _ _ hx, by simp⟩⟩

theorem rel_used (l : Λ) : (∃ x, rel eΩ eΛ r x l) ↔ ∃ x, r x (eΛ l) :=
  ⟨fun ⟨x, hx⟩ => ⟨eΩ x, hx⟩, fun ⟨x, hx⟩ => ⟨eΩ.symm x, by simpa [rel] using hx⟩⟩

/-- **Relabellings of possibilities and marks are native automorphisms acting trivially on the
five modes.** -/
def relabel : NativeAut Ω Λ where
  Φ := ⟨rel eΩ eΛ, rel eΩ.symm eΛ.symm, rel_symm_rel eΩ eΛ, rel_rel_symm eΩ eΛ⟩
  p := 1
  c := fun _ => false
  marks q q' := by
    simp only [Equiv.coe_fn_mk, sameMarks, rel_used]
    exact ⟨fun h l => by simpa using h (eΛ.symm l), fun h l => h (eΛ l)⟩
  occ i q := by
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq, iff_true]
    fin_cases i <;> simp [occE, rel_R, rel_C, rel_F, rel_A]

/-- Exchanging the two parts of a self-join is the relabelling by `Sum.swap` on both sides; it
maps the join of `r, r'` to the join of `r', r`. -/
theorem swap_join (r r' : Ω → Λ → Prop) :
    (relabel (Equiv.sumComm Ω Ω) (Equiv.sumComm Λ Λ)).Φ (sj r r') = sj r' r := by
  funext x l
  rcases x with x | x <;> rcases l with l | l <;> rfl

/-- **Exchanging the parts acts trivially on the roles.** -/
theorem swap_join_trivial (i : Fin 5) :
    (relabel (Equiv.sumComm Ω Ω) (Equiv.sumComm Λ Λ)).p i = i ∧
      (relabel (Equiv.sumComm Ω Ω) (Equiv.sumComm Λ Λ)).c i = false :=
  ⟨rfl, rfl⟩

end Relabel

/-! ## 3. Many-copy joins -/

section Many

variable {Ω Λ ι : Type}

/-- The join of the family `rs` of copies indexed by `ι` (for `ι = Fin n` the `n`-fold join,
for `ι = ℕ` the infinite join): possibility `x` of copy `i` registers mark `l` of copy `j` iff
`i = j` and `rs i x l`. -/
def nj (rs : ι → Ω → Λ → Prop) : Ω × ι → Λ × ι → Prop := fun p q => p.2 = q.2 ∧ rs p.2 p.1 q.1

variable (rs : ι → Ω → Λ → Prop)

theorem nj_R : snapR (nj rs) ↔ ∀ k, snapR (rs k) := by
  constructor
  · intro h k x y l hx hy
    exact congrArg Prod.fst (h (x, k) (y, k) (l, k) ⟨rfl, hx⟩ ⟨rfl, hy⟩)
  · rintro h ⟨x, i⟩ ⟨y, j⟩ ⟨l, k⟩ ⟨hi, hx⟩ ⟨hj, hy⟩
    dsimp only at hi hj hx hy
    subst hi; subst hj
    exact Prod.ext (h _ _ _ _ hx hy) rfl

theorem nj_C : snapC (nj rs) ↔ ∀ k, snapC (rs k) := by
  constructor
  · intro h k x l m hl hm
    exact congrArg Prod.fst (h (x, k) (l, k) (m, k) ⟨rfl, hl⟩ ⟨rfl, hm⟩)
  · rintro h ⟨x, i⟩ ⟨l, j⟩ ⟨m, k⟩ ⟨hj, hl⟩ ⟨hk, hm⟩
    dsimp only at hj hk hl hm
    subst hj; subst hk
    exact Prod.ext (h _ _ _ _ hl hm) rfl

theorem nj_F : snapF (nj rs) ↔ ∀ k, snapF (rs k) := by
  constructor
  · intro h k x
    obtain ⟨⟨l, j⟩, hj, hl⟩ := h (x, k)
    dsimp only at hj hl
    subst hj
    exact ⟨l, hl⟩
  · rintro h ⟨x, k⟩
    obtain ⟨l, hl⟩ := h k x
    exact ⟨(l, k), rfl, hl⟩

theorem nj_used (l : Λ) (k : ι) : (∃ p, nj rs p (l, k)) ↔ ∃ x, rs k x l :=
  ⟨fun ⟨⟨x, j⟩, hj, hx⟩ => by dsimp only at hj hx; subst hj; exact ⟨x, hx⟩,
    fun ⟨x, hx⟩ => ⟨(x, k), rfl, hx⟩⟩

/-- The arena of the many-copy join is the product of the copies' arenas. -/
theorem sameMarks_nj (rs' : ι → Ω → Λ → Prop) :
    sameMarks (nj rs) (nj rs') ↔ ∀ k, sameMarks (rs k) (rs' k) := by
  constructor
  · intro h k l
    have := h (l, k); rwa [nj_used, nj_used] at this
  · rintro h ⟨l, k⟩
    rw [nj_used, nj_used]; exact h k l

/-- On the join a dynamical mode is occupied iff it is occupied in some copy. -/
theorem occ_nj (i : Fin 5) (hi : i = 1 ∨ i = 3 ∨ i = 4) :
    occE (Ω × ι) (Λ × ι) i (nj rs) ↔ ∃ k, occE Ω Λ i (rs k) := by
  rcases hi with rfl | rfl | rfl
  · rw [occE_one, nj_R, not_forall]; simp only [occE_one]
  · rw [occE_three, nj_C, not_forall]; simp only [occE_three]
  · rw [occE_four, nj_F, not_forall]; simp only [occE_four]

theorem or_flip_iff (A B P : Prop) : ¬ ((A ∨ P) ↔ (B ∨ P)) ↔ ¬ (A ↔ B) ∧ ¬ P := by tauto

theorem exists_update_iff {α : Type} [DecidableEq ι] (q : α → Prop) (ss : ι → α) (k : ι)
    (a : α) :
    ¬ ((∃ j, q (ss j)) ↔ ∃ j, q (Function.update ss k a j)) ↔
      ¬ (q (ss k) ↔ q a) ∧ ∀ j, j ≠ k → ¬ q (ss j) := by
  have e1 : (∃ j, q (ss j)) ↔ q (ss k) ∨ ∃ j, j ≠ k ∧ q (ss j) := by
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : j = k
      · subst h; exact Or.inl hj
      · exact Or.inr ⟨j, h, hj⟩
    · rintro (h | ⟨j, -, hj⟩)
      · exact ⟨k, h⟩
      · exact ⟨j, hj⟩
  have e2 : (∃ j, q (Function.update ss k a j)) ↔ q a ∨ ∃ j, j ≠ k ∧ q (ss j) := by
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : j = k
      · subst h; rw [Function.update_self] at hj; exact Or.inl hj
      · rw [Function.update_of_ne h] at hj; exact Or.inr ⟨j, h, hj⟩
    · rintro (h | ⟨j, hjk, hj⟩)
      · exact ⟨k, by rw [Function.update_self]; exact h⟩
      · exact ⟨j, by rw [Function.update_of_ne hjk]; exact hj⟩
  have e3 : (∀ j, j ≠ k → ¬ q (ss j)) ↔ ¬ ∃ j, j ≠ k ∧ q (ss j) := by
    constructor
    · rintro h ⟨j, hj, hq⟩; exact h j hj hq
    · intro h j hj hq; exact h ⟨j, hj, hq⟩
  rw [e1, e2, e3]
  exact or_flip_iff _ _ _

variable [DecidableEq ι]

open Classical in
/-- **Masking in the many-copy join.** A move of copy `k` (the other copies held fixed) flips a
mode of the join exactly when it flips that mode in copy `k` and every other copy leaves the
mode unoccupied. -/
theorem flipSet_nj_update (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) (k : ι)
    (r' : Ω → Λ → Prop) (hm : sameMarks (rs k) r') :
    flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj (Function.update rs k r')) =
      (flipSet (occE Ω Λ) (rs k) r').filter (fun i => ∀ j, j ≠ k → ¬ occE Ω Λ i (rs j)) := by
  obtain ⟨a, b, hab⟩ := hO
  have hOj : snapO (Ω × ι) := ⟨(a, k), (b, k), fun e => hab (congrArg Prod.fst e)⟩
  have hlmj : (l, k) ≠ (m, k) := fun e => hlm (congrArg Prod.fst e)
  have hmj : sameMarks (nj rs) (nj (Function.update rs k r')) := by
    rw [sameMarks_nj]
    intro j
    by_cases h : j = k
    · subst h; rw [Function.update_self]; exact hm
    · rw [Function.update_of_ne h]; exact sameMarks_refl _
  have hdyn : ∀ i : Fin 5, (i = 1 ∨ i = 3 ∨ i = 4) →
      (i ∈ flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj (Function.update rs k r')) ↔
        i ∈ (flipSet (occE Ω Λ) (rs k) r').filter
          (fun i => ∀ j, j ≠ k → ¬ occE Ω Λ i (rs j))) := by
    intro i hi
    rw [Finset.mem_filter, mem_flipSet, mem_flipSet, occ_nj _ i hi, occ_nj _ i hi]
    exact exists_update_iff (occE Ω Λ i) rs k r'
  have hsup : ∀ i : Fin 5, tRole i = .support →
      (i ∈ flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj (Function.update rs k r')) ↔
        i ∈ (flipSet (occE Ω Λ) (rs k) r').filter
          (fun i => ∀ j, j ≠ k → ¬ occE Ω Λ i (rs j))) := by
    intro i hi
    rw [Finset.mem_filter]
    exact iff_of_false (support_not_moved hOj _ _ hlmj i hi _ _ hmj)
      (fun h => support_not_moved ⟨a, b, hab⟩ l m hlm i hi _ _ hm h.1)
  ext i
  fin_cases i
  · exact hsup 0 (by decide)
  · exact hdyn 1 (by decide)
  · exact hsup 2 (by decide)
  · exact hdyn 3 (by decide)
  · exact hdyn 4 (by decide)

open Classical in
/-- When every other copy is completed (R, C, F hold), a move of one copy flips on the join
exactly what it flips on that copy. -/
theorem flipSet_nj_completed (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) (k : ι)
    (r' : Ω → Λ → Prop) (hm : sameMarks (rs k) r') (hc : ∀ j, j ≠ k → Completed (rs j)) :
    flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj (Function.update rs k r')) =
      flipSet (occE Ω Λ) (rs k) r' := by
  rw [flipSet_nj_update rs hO l m hlm k r' hm, Finset.filter_true_of_mem]
  intro i hi j hj
  obtain ⟨h1, h3, h4⟩ := hc j hj
  have hd : tRole i = .dynamical := by
    rcases tRole_cases i with h | h
    · exact absurd hi (support_not_moved hO l m hlm i h _ _ hm)
    · exact h
  rcases dyn_cases i hd with rfl | rfl | rfl
  · rw [occE_one]; exact not_not.2 h1
  · rw [occE_three]; exact not_not.2 h3
  · rw [occE_four]; exact not_not.2 h4

end Many

/-! ## 4. The compatibility algebra of the join does not change with the number of copies -/

section JoinCompat

variable {Ω Λ ι : Type}

variable (Ω Λ ι) in
/-- Compatibility with every move of the join-restricted arena (each copy moves within its own
arena class). -/
def JoinMoveCompatible (ε : Fin 5 → Fin 5 → State → State → ℂ) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    Prop :=
  ∀ rs rs' : ι → Ω → Λ → Prop, (∀ k, sameMarks (rs k) (rs' k)) →
    NumPres (flipOp (flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj rs')) * dG ε h *
      flipOp (flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj rs')))

/-- **The many-copy compatibility algebra is the one-copy algebra, for every number of copies
(finite or infinite).** For any nonempty index type `ι`, compatibility with the moves of the
join-restricted arena is exactly the fine splitting of `ParticleHole` (`u(2) ⊕ u(1)³`): R, C, F
stay pairwise separated. -/
theorem joinMoveCompatible_iff_fine [DecidableEq ι] (k₀ : ι) {a b : Ω} (hab : a ≠ b)
    {κ : Ω → Λ} (hκ : Function.Injective κ) (ε : Fin 5 → Fin 5 → State → State → ℂ)
    (hε : ∀ p q S T, ε p q S T ≠ 0) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    JoinMoveCompatible Ω Λ ι ε h ↔
      ∀ i j, i ≠ j → (tRole i = .dynamical ∨ tRole j = .dynamical) → h i j = 0 := by
  have hlm : κ a ≠ κ b := fun e => hab (hκ e)
  have hO : snapO Ω := ⟨a, b, hab⟩
  have hc : ∀ j, j ≠ k₀ → Completed ((fun _ : ι => gr κ) j) := fun _ _ => completed_gr hκ
  have upd : ∀ (r' : Ω → Λ → Prop), sameMarks (gr κ) r' →
      ∀ j, sameMarks ((fun _ : ι => gr κ) j) (Function.update (fun _ : ι => gr κ) k₀ r' j) := by
    intro r' hr' j
    by_cases hj : j = k₀
    · subst hj; rw [Function.update_self]; exact hr'
    · rw [Function.update_of_ne hj]; exact sameMarks_refl _
  constructor
  · intro H
    have h13 := (conj_numPres_iff ε hε _ h).1
      (H _ _ (upd _ (marks_grRC κ a b)))
    have h34 := (conj_numPres_iff ε hε _ h).1
      (H _ _ (upd _ (marks_grCF κ a b hab)))
    rw [flipSet_nj_completed _ hO _ _ hlm k₀ _ (marks_grRC κ a b) hc,
      flipSet_grRC hκ hab] at h13
    rw [flipSet_nj_completed _ hO _ _ hlm k₀ _ (marks_grCF κ a b hab) hc,
      flipSet_grCF hκ hab] at h34
    exact fine_of_13_34 h h13 h34
  · intro H rs rs' hm
    have hOj : snapO (Ω × ι) := ⟨(a, k₀), (b, k₀), fun e => hab (congrArg Prod.fst e)⟩
    have hlmj : (κ a, k₀) ≠ (κ b, k₀) := fun e => hlm (congrArg Prod.fst e)
    exact (moveCompatible_iff_fine hOj _ _ hlmj ε hε h).2 H (nj rs) (nj rs')
      ((sameMarks_nj rs rs').2 hm)

/-- The full joined arena (every registration of the joined frame, cross-registrations
included) has the same compatibility algebra: it is a standard frame. -/
theorem fullJoinMoveCompatible_iff_fine (k₀ : ι) {a b : Ω} (hab : a ≠ b) (l m : Λ)
    (hlm : l ≠ m) (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0)
    (h : Matrix (Fin 5) (Fin 5) ℂ) :
    MoveCompatible (Ω × ι) (Λ × ι) ε h ↔
      ∀ i j, i ≠ j → (tRole i = .dynamical ∨ tRole j = .dynamical) → h i j = 0 :=
  moveCompatible_iff_fine ⟨(a, k₀), (b, k₀), fun e => hab (congrArg Prod.fst e)⟩ (l, k₀) (m, k₀)
    (fun e => hlm (congrArg Prod.fst e)) ε hε h

/-- Native automorphisms of the many-copy joined frame fix R, C and F. -/
theorem nj_native_fix (k₀ : ι) (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (A : NativeAut (Ω × ι) (Λ × ι)) :
    ∀ i, tRole i = .dynamical → A.p i = i ∧ A.c i = false := by
  obtain ⟨a, b, hab⟩ := hO
  exact A.fix_dynamical ⟨(a, k₀), (b, k₀), fun e => hab (congrArg Prod.fst e)⟩ (l, k₀) (m, k₀)
    (fun e => hlm (congrArg Prod.fst e))

/-- Permuting the copies is a relabelling: a native automorphism acting trivially on the
modes, carrying the join of `rs` to the join of the permuted family. -/
theorem copyPerm_nj (π : Equiv.Perm ι) (rs : ι → Ω → Λ → Prop) :
    (relabel (Equiv.prodCongr (Equiv.refl Ω) π) (Equiv.prodCongr (Equiv.refl Λ) π)).Φ (nj rs) =
      nj (fun k => rs (π k)) := by
  funext p q
  apply propext
  simp only [relabel, Equiv.coe_fn_mk, rel, nj, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_fst, Prod.map_snd, id_eq]
  rw [π.injective.eq_iff]

end JoinCompat

/-! ## 5. Which flip sets occur: one copy against two -/

section FlipGroup

/-- A registration of the two-point frame, by its four entries. -/
def encB (b0 b1 b2 b3 : Bool) : Bool → Bool → Bool := fun x l => cond x (cond l b3 b2) (cond l b1 b0)

/-- Kernel check over all 256 pairs of registrations of the two-point frame. -/
theorem parity_kernel : ∀ b0 b1 b2 b3 c0 c1 c2 c3 : Bool,
    (∀ l, (∃ x, encB b0 b1 b2 b3 x l = true) ↔ (∃ x, encB c0 c1 c2 c3 x l = true)) →
    ((¬ ((∀ x y l, encB b0 b1 b2 b3 x l = true → encB b0 b1 b2 b3 y l = true → x = y) ↔
        (∀ x y l, encB c0 c1 c2 c3 x l = true → encB c0 c1 c2 c3 y l = true → x = y))) ↔
      ¬ ((¬ ((∀ x l m, encB b0 b1 b2 b3 x l = true → encB b0 b1 b2 b3 x m = true → l = m) ↔
            (∀ x l m, encB c0 c1 c2 c3 x l = true → encB c0 c1 c2 c3 x m = true → l = m))) ↔
         (¬ ((∀ x, ∃ l, encB b0 b1 b2 b3 x l = true) ↔
            (∀ x, ∃ l, encB c0 c1 c2 c3 x l = true))))) := by
  decide

theorem enc_surj (q : Bool → Bool → Prop) :
    ∃ b0 b1 b2 b3 : Bool, q = fun x l => encB b0 b1 b2 b3 x l = true := by
  classical
  refine ⟨decide (q false false), decide (q false true), decide (q true false),
    decide (q true true), ?_⟩
  funext x l
  apply propext
  cases x <;> cases l <;> simp [encB]

/-- On the two-point frame every move flips an even number of the roles R, C, F. -/
theorem bool_parity (r r' : Bool → Bool → Prop) (hm : sameMarks r r') :
    (¬ (snapR r ↔ snapR r')) ↔ ¬ ((¬ (snapC r ↔ snapC r')) ↔ ¬ (snapF r ↔ snapF r')) := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := enc_surj r
  obtain ⟨c0, c1, c2, c3, rfl⟩ := enc_surj r'
  exact parity_kernel b0 b1 b2 b3 c0 c1 c2 c3 hm

theorem G2_of_parity : ∀ D : State, (∀ i ∈ D, i = 1 ∨ i = 3 ∨ i = 4) →
    ((1 ∈ D) ↔ ¬ ((3 ∈ D) ↔ (4 ∈ D))) → D ∈ G2 := by
  decide

/-- **One copy.** On the two-point frame the flip set of every move lies in
`G2 = {∅, {C, F}, {R, F}, {R, C}}` (and each occurs, `G2_occurs`): the move flips form the even
subgroup of the subsets of {R, C, F}. -/
theorem bool_frame_flips_in_G2 (r r' : Bool → Bool → Prop) (hm : sameMarks r r') :
    flipSet (occE Bool Bool) r r' ∈ G2 := by
  apply G2_of_parity
  · intro i hi
    rcases tRole_cases i with h | h
    · exact absurd hi (support_not_moved ⟨false, true, by decide⟩ false true (by decide) i h r r' hm)
    · exact dyn_cases i h
  · have h := bool_parity r r' hm
    simp only [not_iff_not] at h
    simpa only [mem_flipSet, occE_one, occE_three, occE_four, not_iff_not] using h

variable {Ω Λ ι : Type} [DecidableEq ι]

/-- Two copies: copy `k₀` starts at `start`, copy `k₁` holds `mask`, the others hold `base`. -/
def twoCopy (k₀ k₁ : ι) (base mask start : Ω → Λ → Prop) : ι → Ω → Λ → Prop :=
  Function.update (Function.update (fun _ => base) k₁ mask) k₀ start

open Classical in
/-- A move of copy `k₀` against a fixed mask in copy `k₁` and completed copies elsewhere flips on
the join the part's flip set minus the modes the mask occupies. -/
theorem masked_move (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) {k₀ k₁ : ι} (hk : k₀ ≠ k₁)
    {base mask start fin : Ω → Λ → Prop} (hbase : Completed base) (hm : sameMarks start fin) :
    ∃ rs rs' : ι → Ω → Λ → Prop, (∀ k, sameMarks (rs k) (rs' k)) ∧
      flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj rs') =
        (flipSet (occE Ω Λ) start fin).filter (fun i => ¬ occE Ω Λ i mask) := by
  set rs := twoCopy k₀ k₁ base mask start with hrs
  have h0 : rs k₀ = start := Function.update_self _ _ _
  have h1 : rs k₁ = mask := by
    rw [hrs, twoCopy, Function.update_of_ne hk.symm, Function.update_self]
  have h2 : ∀ j, j ≠ k₀ → j ≠ k₁ → rs j = base := by
    intro j hj hj'
    rw [hrs, twoCopy, Function.update_of_ne hj, Function.update_of_ne hj']
  refine ⟨rs, Function.update rs k₀ fin, ?_, ?_⟩
  · intro j
    by_cases h : j = k₀
    · subst h; rw [Function.update_self, h0]; exact hm
    · rw [Function.update_of_ne h]; exact sameMarks_refl _
  · rw [flipSet_nj_update rs hO l m hlm k₀ fin (h0 ▸ hm), h0]
    apply Finset.filter_congr
    intro i hi
    have hd : i = 1 ∨ i = 3 ∨ i = 4 := by
      rcases tRole_cases i with h | h
      · exact absurd hi (support_not_moved hO l m hlm i h _ _ hm)
      · exact dyn_cases i h
    constructor
    · intro H
      have := H k₁ hk.symm
      rwa [h1] at this
    · intro H j hj
      by_cases hj' : j = k₁
      · subst hj'; rwa [h1]
      · rw [h2 j hj hj']
        obtain ⟨b1, b3, b4⟩ := hbase
        rcases hd with rfl | rfl | rfl
        · rw [occE_one]; exact not_not.2 b1
        · rw [occE_three]; exact not_not.2 b3
        · rw [occE_four]; exact not_not.2 b4

theorem emp_R : snapR (emp : Ω → Λ → Prop) := fun _ _ _ h => h.elim
theorem emp_C : snapC (emp : Ω → Λ → Prop) := fun _ _ _ h => h.elim
theorem emp_not_F (a : Ω) : ¬ snapF (emp : Ω → Λ → Prop) := fun h => (h a).choose_spec

/-- **Two copies.** On the join of two (or more) copies of a two-point frame each single role
flips alone: `{R}`, `{C}` and `{F}` are flip sets of join moves, though none is a flip set of a
single copy (`bool_frame_flips_in_G2`). So the flip group grows from `G2` (order 4) at `n = 1` to
all subsets of {R, C, F} (order 8) at every `n ≥ 2`. -/
theorem two_copy_singletons {k₀ k₁ : ι} (hk : k₀ ≠ k₁) {a b : Ω} (hab : a ≠ b)
    (hP : ∀ x, x = a ∨ x = b) {κ : Ω → Λ} (hκ : Function.Injective κ) :
    (∃ rs rs' : ι → Ω → Λ → Prop, (∀ k, sameMarks (rs k) (rs' k)) ∧
      flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj rs') = {1}) ∧
    (∃ rs rs' : ι → Ω → Λ → Prop, (∀ k, sameMarks (rs k) (rs' k)) ∧
      flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj rs') = {3}) ∧
    (∃ rs rs' : ι → Ω → Λ → Prop, (∀ k, sameMarks (rs k) (rs' k)) ∧
      flipSet (occE (Ω × ι) (Λ × ι)) (nj rs) (nj rs') = {4}) := by
  classical
  have hlm : κ a ≠ κ b := fun e => hab (hκ e)
  have hO : snapO Ω := ⟨a, b, hab⟩
  obtain ⟨e1, e2⟩ := move_flipSets a b hab (κ a) (κ b) hlm
  simp only [hP, implies_true, ↓reduceIte] at e1 e2
  have eR : occE Ω Λ 1 emp ↔ False := by rw [occE_one]; simp [emp_R]
  have eC : occE Ω Λ 3 emp ↔ False := by rw [occE_three]; simp [emp_C]
  have eF : occE Ω Λ 4 emp ↔ True := by rw [occE_four]; simp [emp_not_F a]
  have mR : occE Ω Λ 1 (rAB a b (κ a)) ↔ True := by
    rw [occE_one]
    simp only [iff_true]
    exact fun h => hab (h a b (κ a) ⟨Or.inl rfl, rfl⟩ ⟨Or.inr rfl, rfl⟩)
  have mF : occE Ω Λ 4 (rAB a b (κ a)) ↔ False := by
    rw [occE_four]
    simp only [iff_false, not_not]
    exact fun x => ⟨κ a, hP x, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨rs, rs', h1, h2⟩ := masked_move (ι := ι) hO _ _ hlm hk (completed_gr hκ)
      (mask := emp) (rMove_marks a b (κ a))
    refine ⟨rs, rs', h1, ?_⟩
    rw [h2, e1]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd (eF.2 trivial) h
    · rintro rfl; exact ⟨Or.inl rfl, fun h => eR.1 h⟩
  · obtain ⟨rs, rs', h1, h2⟩ := masked_move (ι := ι) hO _ _ hlm hk (completed_gr hκ)
      (mask := emp) (sMove_marks a b (κ a) (κ b))
    refine ⟨rs, rs', h1, ?_⟩
    rw [h2, e2]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd (eF.2 trivial) h
    · rintro rfl; exact ⟨Or.inl rfl, fun h => eC.1 h⟩
  · obtain ⟨rs, rs', h1, h2⟩ := masked_move (ι := ι) hO _ _ hlm hk (completed_gr hκ)
      (mask := rAB a b (κ a)) (rMove_marks a b (κ a))
    refine ⟨rs, rs', h1, ?_⟩
    rw [h2, e1]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd (mR.2 trivial) h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, fun h => mF.1 h⟩

end FlipGroup

/-! ## 6. The mixture channel in the many-copy limit -/

section Limit

/-- The weights of a mixture concentrated on the empty flip. -/
def delta0 : State → ℂ := fun D => if D = ∅ then 1 else 0

/-- A mixture concentrated on the empty flip is the identity channel. -/
theorem avgConj_delta0 (G : Finset State) (h0 : ∅ ∈ G) (X : Matrix State State ℂ) :
    avgConj G delta0 X = X := by
  unfold avgConj
  rw [Finset.sum_eq_single (∅ : State)]
  · simp [delta0, flipOp_empty_conj]
  · intro D _ hD; simp [delta0, hD]
  · intro h; exact absurd h0 h

/-- **The limiting channel is vacuous.** If the mixture weights concentrate on the empty flip
(as the move-count weights of the many-copy join do, computed in the report), the limiting
channel is the identity: every `h` passes, including one mixing every pair of modes, so the
limit is symmetric under every permutation of R, C, F only because it constrains nothing (M1 is
lost too). -/
theorem limit_channel_vacuous (G : Finset State) (h0 : ∅ ∈ G)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) :
    (∀ h, ExpCompatible G delta0 ε h) ∧ ExpCompatible G delta0 ε allOnes ∧
      ¬ PresType tRole allOnes := by
  have H : ∀ h, ExpCompatible G delta0 ε h := fun h => by
    unfold ExpCompatible; rw [avgConj_delta0 G h0]; exact dG_numPres ε h
  exact ⟨H, H allOnes, allOnes_not_presType⟩

end Limit

/-! ## 7. Closure as a quotient: a re-presentation cannot permute readable roles -/

section Quotient

open ToE.FutureQuotient

variable {X O : Type*} (f : X → X) (rd : X → O)

/-- A re-presentation commuting with the step and preserving the readout preserves every
observable that is constant on future-equivalence classes. -/
theorem gauge_preserves_observable (g : X → X) (hgf : ∀ x, g (f x) = f (g x))
    (hgr : ∀ x, rd (g x) = rd x) (q : X → Prop)
    (hq : ∀ x y, futureEquiv f rd x y → (q x ↔ q y)) (x : X) : q (g x) ↔ q x :=
  hq _ _ (gauge_futureEquiv f rd g hgf hgr x)

variable {Ω Λ : Type}

/-- **No gauge permutes readable roles.** Let the states `X` carry snapshots on a standard frame
(every snapshot realised), with step `f` and readout `rd` such that the five carrier occupations
are constant on future-equivalence classes (for instance, functions of the readout). Then a
re-presentation commuting with the step, preserving the readout and carrying the occupations to
permuted (possibly particle–hole exchanged) occupations fixes R, C and F and exchanges none. -/
theorem quotient_gauge_fixes_roles (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (snap : X → Ω → Λ → Prop) (hsurj : Function.Surjective snap)
    (hcode : ∀ i x y, futureEquiv f rd x y → (occE Ω Λ i (snap x) ↔ occE Ω Λ i (snap y)))
    (g : X → X) (hgf : ∀ x, g (f x) = f (g x)) (hgr : ∀ x, rd (g x) = rd x)
    (p : Equiv.Perm (Fin 5)) (c : Fin 5 → Bool)
    (hg : ∀ i x, occE Ω Λ i (snap (g x)) ↔ (occE Ω Λ (p i) (snap x) ↔ c i = false)) :
    ∀ i, tRole i = .dynamical → p i = i ∧ c i = false := by
  have hocc : ∀ i r, occE Ω Λ i r ↔ (occE Ω Λ (p i) r ↔ c i = false) := by
    intro i r
    obtain ⟨x, rfl⟩ := hsurj r
    rw [← hg i x]
    exact (gauge_preserves_observable f rd g hgf hgr (fun x => occE Ω Λ i (snap x))
      (hcode i) x).symm
  let A : NativeAut Ω Λ := ⟨Equiv.refl _, p, c, fun _ _ => Iff.rfl, hocc⟩
  exact A.fix_dynamical hO l m hlm

/-- The same when the occupations are functions of the readout itself. -/
theorem readout_gauge_fixes_roles (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (snap : X → Ω → Λ → Prop) (hsurj : Function.Surjective snap)
    (hfac : ∀ i x y, rd x = rd y → (occE Ω Λ i (snap x) ↔ occE Ω Λ i (snap y)))
    (g : X → X) (hgf : ∀ x, g (f x) = f (g x)) (hgr : ∀ x, rd (g x) = rd x)
    (p : Equiv.Perm (Fin 5)) (c : Fin 5 → Bool)
    (hg : ∀ i x, occE Ω Λ i (snap (g x)) ↔ (occE Ω Λ (p i) (snap x) ↔ c i = false)) :
    ∀ i, tRole i = .dynamical → p i = i ∧ c i = false :=
  quotient_gauge_fixes_roles f rd hO l m hlm snap hsurj
    (fun i x y h => hfac i x y (futureEquiv_readout f rd h)) g hgf hgr p c hg

/-- **Even a readout that records only the arena does not free the roles.** A bijective
re-presentation of snapshots that preserves the marks in use (the frame data, the coarsest
readout the arena criterion uses) and carries occupations to permuted occupations is a native
automorphism, so it fixes R, C and F. The occupations need not be functions of this readout. -/
theorem arenaReadout_gauge_fixes_roles (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (g : (Ω → Λ → Prop) ≃ (Ω → Λ → Prop))
    (hgr : ∀ r, ToE.ArenaTyping.usedMarks (g r) = ToE.ArenaTyping.usedMarks r)
    (p : Equiv.Perm (Fin 5)) (c : Fin 5 → Bool)
    (hg : ∀ i r, occE Ω Λ i (g r) ↔ (occE Ω Λ (p i) r ↔ c i = false)) :
    ∀ i, tRole i = .dynamical → p i = i ∧ c i = false := by
  have marks : ∀ r r', sameMarks (g r) (g r') ↔ sameMarks r r' := by
    intro r r'
    rw [ToE.ArenaTyping.sameMarks_iff_usedMarks, ToE.ArenaTyping.sameMarks_iff_usedMarks,
      hgr, hgr]
  exact NativeAut.fix_dynamical hO l m hlm ⟨g, p, c, marks, hg⟩

/-- **The coarse alternative is chosen, not native.** With a readout that records nothing, every
map is a re-presentation, the recipient is a single point, and R is not a function of the
readout (it differs between two snapshots of the same arena). Only there can the R/C/F
distinction be called a gauge redundancy, and only because every distinction is. -/
theorem constant_readout_trivial (f : (Bool → Bool → Prop) → (Bool → Bool → Prop)) :
    (∀ g : (Bool → Bool → Prop) → (Bool → Bool → Prop),
      ∀ r, Recipient.mk f (fun _ => ()) (g r) = Recipient.mk f (fun _ => ()) r) ∧
    (∃ r r' : Bool → Bool → Prop, futureEquiv f (fun _ => ()) r r' ∧ snapR r ∧ ¬ snapR r') := by
  refine ⟨fun g r => (Recipient.mk_eq_iff f _ _ _).2 (fun _ => rfl), ?_⟩
  obtain ⟨r', -, h1, h2⟩ := R_not_arena
  exact ⟨idSnap, r', fun _ => rfl, h1, h2⟩

end Quotient

/-! ## 8. Closure and spine: where R ↔ C becomes a symmetry, and why F never joins -/

section Closure

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The registration pattern (support) of a weight matrix. -/
def supp (M : Matrix n n ℝ) : n → n → Prop := fun x l => M x l ≠ 0

/-- At closure F always holds: every row of a doubly stochastic matrix has a nonzero entry. -/
theorem closure_F {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) : snapF (supp M) := by
  intro x
  by_contra h
  simp only [supp, not_exists, not_not] at h
  have := sum_row_of_mem_doublyStochastic hM x
  simp [h] at this

theorem entry_one_of_R {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n)
    (hR : snapR (supp M)) {x l : n} (hx : M x l ≠ 0) : M x l = 1 := by
  have hcol := sum_col_of_mem_doublyStochastic hM l
  rw [Finset.sum_eq_single x] at hcol
  · exact hcol
  · intro y _ hy
    by_contra h
    exact hy (hR y x l h hx)
  · intro h; exact absurd (Finset.mem_univ x) h

theorem closure_R_imp_C {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n)
    (hR : snapR (supp M)) : snapC (supp M) := by
  intro x l m hl hm
  by_contra hlm
  have h1 := entry_one_of_R hM hR hl
  have h2 := entry_one_of_R hM hR hm
  have hrow := sum_row_of_mem_doublyStochastic hM x
  have hle : ∑ j ∈ ({l, m} : Finset n), M x j ≤ ∑ j, M x j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => nonneg_of_mem_doublyStochastic hM)
  rw [Finset.sum_pair hlm, h1, h2, hrow] at hle
  norm_num at hle

/-- **At closure R and C coincide**: on the support of a doubly stochastic matrix R holds iff C
holds (iff the matrix is a permutation matrix). -/
theorem closure_R_iff_C {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    snapR (supp M) ↔ snapC (supp M) := by
  have hT : Mᵀ ∈ doublyStochastic ℝ n := transpose_mem_doublyStochastic_iff.2 hM
  refine ⟨closure_R_imp_C hM, fun hC => ?_⟩
  have h1 : snapR (supp Mᵀ) := fun x y l hx hy => hC l x y hx hy
  have h2 := closure_R_imp_C hT h1
  exact fun x y l hx hy => h2 l x y hx hy

/-- Transposition is a symmetry of the closure feasibility set and exchanges R and C. -/
theorem closure_transpose (M : Matrix n n ℝ) :
    (Mᵀ ∈ doublyStochastic ℝ n ↔ M ∈ doublyStochastic ℝ n) ∧
      (snapR (supp Mᵀ) ↔ snapC (supp M)) ∧ (snapC (supp Mᵀ) ↔ snapR (supp M)) :=
  ⟨transpose_mem_doublyStochastic_iff,
    ⟨fun h x l m hl hm => h l m x hl hm, fun h x y l hx hy => h l x y hx hy⟩,
    ⟨fun h x y l hx hy => h l x y hx hy, fun h x l m hl hm => h l m x hl hm⟩⟩

/-- The uniform matrix. -/
noncomputable def unif (n : Type) [Fintype n] : Matrix n n ℝ := fun _ _ => (Fintype.card n : ℝ)⁻¹

theorem unif_mem {a : n} : unif n ∈ doublyStochastic ℝ n := by
  have hc : (Fintype.card n : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => by simp [unif], fun _ => ?_, fun _ => ?_⟩ <;>
    simp [unif, Finset.sum_const, Finset.card_univ, hc]

omit [DecidableEq n] in
theorem unif_not_R {a b : n} (hab : a ≠ b) : ¬ snapR (supp (unif n)) := by
  have hc : (Fintype.card n : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  intro h
  exact hab (h a b a (by simp [supp, unif, hc]) (by simp [supp, unif, hc]))

omit [Fintype n] in
theorem one_R : snapR (supp (1 : Matrix n n ℝ)) := by
  intro x y l hx hy
  simp only [supp, one_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at hx hy
  rw [hx, hy]

/-- **F does not join R and C at closure.** On a closure set with two distinct points no
self-map of the feasible set carries the occupation of F to that of R, with or without
particle–hole exchange: F is unoccupied on every feasible state, R is occupied on some and
unoccupied on others. -/
theorem closure_F_not_R {a b : n} (hab : a ≠ b) (c : Bool) :
    ¬ ∃ Φ : Matrix n n ℝ → Matrix n n ℝ, (∀ M ∈ doublyStochastic ℝ n, Φ M ∈ doublyStochastic ℝ n) ∧
      ∀ M ∈ doublyStochastic ℝ n,
        (¬ snapF (supp (Φ M)) ↔ (¬ snapR (supp M) ↔ c = false)) := by
  rintro ⟨Φ, hΦ, h⟩
  cases c
  · have := h _ (unif_mem (a := a))
    simp only [iff_true] at this
    exact this.2 (unif_not_R hab) (closure_F (hΦ _ (unif_mem (a := a))))
  · have h1 := h 1 (doublyStochastic ℝ n).one_mem
    simp only [Bool.true_eq_false, iff_false, not_not] at h1
    exact h1.2 one_R (closure_F (hΦ _ (doublyStochastic ℝ n).one_mem))

/-- **At the spine's zeros every role is frozen.** The unique zeros of κ + σ are completed
registrations (`SpineJoin.unique_zero_is_completed`); their supports satisfy R, C and F, so the
three dynamical modes are all unoccupied there. Any permutation of R, C, F is a symmetry of the
occupations on this set, vacuously. -/
theorem completed_frozen (σ : Equiv.Perm n) :
    snapR (supp (σ.permMatrix ℝ)) ∧ snapC (supp (σ.permMatrix ℝ)) ∧
      snapF (supp (σ.permMatrix ℝ)) := by
  have e : ∀ x l, supp (σ.permMatrix ℝ) x l ↔ σ x = l := by
    intro x l
    rw [supp, ToE.SpineJoin.permMatrix_entry]
    split_ifs with h <;> simp [h]
  refine ⟨fun x y l hx hy => ?_, fun x l m hl hm => ?_, fun x => ⟨σ x, (e x _).2 rfl⟩⟩
  · rw [e] at hx hy; exact σ.injective (hx.trans hy.symm)
  · rw [e] at hl hm; exact hl.symm.trans hm

end Closure

/-! ## 9. The survival theorem -/

/-- **The R/C/F distinction survives joining, the many-copy limit and closure.** For the join of
two two-point frames and for the `ι`-fold join of a two-point frame (any nonempty `ι`, finite or
infinite) every native automorphism fixes R, C, F, and the join-move compatibility algebra is
the fine splitting; on the closure set R and C coincide while no self-map carries F to R. -/
theorem distinction_survives {ι : Type} [DecidableEq ι] (k₀ : ι)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0)
    (h : Matrix (Fin 5) (Fin 5) ℂ) :
    (∀ A : NativeAut (Bool ⊕ Bool) (Bool ⊕ Bool),
      ∀ i, tRole i = .dynamical → A.p i = i ∧ A.c i = false) ∧
    (∀ A : NativeAut (Bool × ι) (Bool × ι),
      ∀ i, tRole i = .dynamical → A.p i = i ∧ A.c i = false) ∧
    (JoinMoveCompatible Bool Bool ι ε h ↔
      ∀ i j, i ≠ j → (tRole i = .dynamical ∨ tRole j = .dynamical) → h i j = 0) ∧
    (∀ M ∈ doublyStochastic ℝ (Fin 2), snapR (supp M) ↔ snapC (supp M)) ∧
    (∀ c : Bool, ¬ ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ M ∈ doublyStochastic ℝ (Fin 2), Φ M ∈ doublyStochastic ℝ (Fin 2)) ∧
      ∀ M ∈ doublyStochastic ℝ (Fin 2),
        (¬ snapF (supp (Φ M)) ↔ (¬ snapR (supp M) ↔ c = false))) :=
  ⟨fun A => join_native_fix ⟨false, true, by decide⟩ false true (by decide) A,
    fun A => nj_native_fix k₀ ⟨false, true, by decide⟩ false true (by decide) A,
    joinMoveCompatible_iff_fine k₀ (a := false) (b := true) (by decide) (κ := id)
      Function.injective_id ε hε h,
    fun _ hM => closure_R_iff_C hM,
    fun c => closure_F_not_R (a := (0 : Fin 2)) (b := 1) (by decide) c⟩

end ToE.JoinAndLimit
