import Mathlib
import SixConditions
import RoleSplit

/-!
# The carrier count as the least number of modes that keeps the required distinctions

The owner's formulation: `n* = min { n : a carrier with n modes preserves all required
distinctions }`, with the required distinctions defined without the Standard Model.

## What the required distinctions are here

The six registration conditions are those of `SixConditions`. Five of them (O, R, A, C, F) are
fixed by the registration at a single replay; S is not (`RoleSplit.S_not_single_replay`). The
*status* of a registration at a replay is the vector of truth values `(O, R, A, C, F) ∈ Bool⁵`.
The required distinctions are: two registrations whose status vectors differ must be told apart.
Nothing here mentions anomalies, chirality, gauge groups or any physics; the only inputs are the
definitions of the six conditions.

## Results

* `realised_iff_ok`: the exact set of status vectors that some registration realises at some
  replay. It is not all 32 vectors. When O fails (at most one possibility), R holds automatically,
  C forces A, and a failure of C forces F; so only 4 vectors have O false. All 16 vectors with O
  true are realised, by joining the independence countermodels side by side (`join`).
* `card_realised`: the realised set has exactly 20 elements.
* `lower_bound`: any encoding into `n` two-state modes that is injective on the realised set has
  `n ≥ 5`, since `2⁴ = 16 < 20`. No locality premise is used.
* `lose_distinction`: the same, stated as "fewer than five modes merge two different realised
  statuses".
* `five_suffice`, `nstar_eq_five`: five two-state modes suffice, so `n* = 5`.
* `three_ternary_modes_suffice`: the lower bound needs two-state modes. With three-state modes,
  three modes already encode the 20 statuses injectively (`20 ≤ 27`).
* `local_lower_bound`: for mode-local encodings (each mode belongs to one condition and records
  only that condition's truth value), at least five modes are needed whatever the number of states
  per mode. This uses only that each of the five conditions can be flipped alone between two
  realised statuses (`flip_realised`).
* `local_five_suffice`: five mode-local two-state modes suffice.
* `six_with_persistence`, `local_six_with_persistence`: if S is also counted as a required
  distinction (status at a pair of replays), at least 33 six-vectors are realised and both bounds
  become six. So the number five is exactly the number of single-replay conditions.

## Relation to `carrier_size_not_forced`

That theorem says that the conditions leave the number of *possibilities* `|Ω|` of a system that
satisfies all six free (any `n ≥ 2`). The bound here is about a different object: the number of
modes of a record of *which conditions hold*, across all registrations. A system satisfying all
six has the single status `(1,1,1,1,1)`; the 20 statuses range over registrations that may fail
conditions. So there is no contradiction: `|Ω|` is free while the status record needs five modes.

## What stays open

* That "a carrier mode records the status of a condition" is an identification, not a theorem: the
  carrier is taken to be a record of registration status. The counting is forced once that is
  granted; the identification itself is the remaining bridge.
* Two-state modes (from fermionic exclusion) are needed for the injectivity-only bound; the
  mode-local bound does not need them but needs the locality premise instead.
* Excluding S rests on reading "carrier at a snapshot" as single-replay (RoleSplit); counting S
  gives six.
-/

namespace ToE.CarrierDistinctions

open ToE.SixConditions

/-! ## Status vectors and the realised set -/

/-- `v` is the status `(O, R, A, C, F)` of `s` at replay `t`. -/
def Realises (s : System) (t : Nat) (v : Fin 5 → Bool) : Prop :=
  (CondO s ↔ v 0 = true) ∧ (RAt s t ↔ v 1 = true) ∧ (AAt s t ↔ v 2 = true) ∧
    (CAt s t ↔ v 3 = true) ∧ (FAt s t ↔ v 4 = true)

/-- Some registration has status `v` at some replay. -/
def Realised (v : Fin 5 → Bool) : Prop := ∃ (s : System) (t : Nat), Realises s t v

/-- The explicit test: O holds, or else R holds, C forces A, and a failure of C forces F. -/
def okb (v : Fin 5 → Bool) : Bool := v 0 || (v 1 && (!v 3 || v 2) && (v 3 || v 4))

/-! ### Necessity: without O the other conditions are constrained -/

theorem realised_imp_ok {v : Fin 5 → Bool} (h : Realised v) : okb v = true := by
  obtain ⟨s, t, h0, h1, h2, h3, h4⟩ := h
  by_cases hO : CondO s
  · simp [okb, h0.1 hO]
  · have sub : ∀ a b : s.Ω, a = b := fun a b => by
      by_contra hab; exact hO ⟨a, b, hab⟩
    have e1 : v 1 = true := h1.1 (fun x y _ _ _ => sub x y)
    have i2 : v 3 = true → v 2 = true := by
      intro hv
      have hC := h3.2 hv
      apply h2.1
      classical
      by_cases hex : ∃ x l, s.reg x l t
      · obtain ⟨x, l, hxl⟩ := hex
        refine ⟨[l], fun y m hym => ?_⟩
        rw [sub y x] at hym
        simp [hC x m l hym hxl]
      · exact ⟨[], fun y m hym => (hex ⟨y, m, hym⟩).elim⟩
    have i4 : v 3 = false → v 4 = true := by
      intro hv
      have hnC : ¬ CAt s t := fun hc => by rw [h3.1 hc] at hv; exact Bool.noConfusion hv
      apply h4.1
      simp only [CAt, not_forall] at hnC
      obtain ⟨x, l, m, hl, _, _⟩ := hnC
      exact fun y => ⟨l, sub x y ▸ hl⟩
    have key : ∀ a b c d e : Bool, b = true → (d = true → c = true) → (d = false → e = true) →
        (a || (b && (!d || c) && (d || e))) = true := by decide
    exact key _ _ _ _ _ e1 i2 i4

/-! ### Sufficiency: building every allowed status

Systems are joined side by side; each condition then holds for the join exactly when it holds
for both parts, so failures can be combined freely. -/

def joinReg (s₁ s₂ : System) : s₁.Ω ⊕ s₂.Ω → s₁.Λ ⊕ s₂.Λ → Nat → Prop
  | .inl x, .inl l, t => s₁.reg x l t
  | .inr x, .inr l, t => s₂.reg x l t
  | _, _, _ => False

def join (s₁ s₂ : System) : System := ⟨s₁.Ω ⊕ s₂.Ω, s₁.Λ ⊕ s₂.Λ, joinReg s₁ s₂⟩

section Join
variable (s₁ s₂ : System) (t : Nat)

theorem O_join (h : CondO s₁) : CondO (join s₁ s₂) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨.inl a, .inl b, fun e => hab (Sum.inl_injective e)⟩

theorem R_join : RAt (join s₁ s₂) t ↔ RAt s₁ t ∧ RAt s₂ t := by
  constructor
  · intro h
    exact ⟨fun x y l hx hy => Sum.inl_injective (h (.inl x) (.inl y) (.inl l) hx hy),
      fun x y l hx hy => Sum.inr_injective (h (.inr x) (.inr y) (.inr l) hx hy)⟩
  · rintro ⟨h₁, h₂⟩ (x | x) (y | y) (l | l) hx hy <;>
      simp only [join, joinReg] at hx hy
    · exact congrArg _ (h₁ x y l hx hy)
    · exact congrArg _ (h₂ x y l hx hy)

theorem A_join : AAt (join s₁ s₂) t ↔ AAt s₁ t ∧ AAt s₂ t := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨⟨L.filterMap Sum.getLeft?, fun x l hx => ?_⟩,
      ⟨L.filterMap Sum.getRight?, fun x l hx => ?_⟩⟩
    · exact List.mem_filterMap.2 ⟨.inl l, hL (.inl x) (.inl l) hx, rfl⟩
    · exact List.mem_filterMap.2 ⟨.inr l, hL (.inr x) (.inr l) hx, rfl⟩
  · rintro ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩
    refine ⟨L₁.map .inl ++ L₂.map .inr, ?_⟩
    rintro (x | x) (l | l) h <;> simp only [join, joinReg] at h
    · exact List.mem_append_left _ (List.mem_map_of_mem (h₁ x l h))
    · exact List.mem_append_right _ (List.mem_map_of_mem (h₂ x l h))

theorem C_join : CAt (join s₁ s₂) t ↔ CAt s₁ t ∧ CAt s₂ t := by
  constructor
  · intro h
    exact ⟨fun x l m hl hm => Sum.inl_injective (h (.inl x) (.inl l) (.inl m) hl hm),
      fun x l m hl hm => Sum.inr_injective (h (.inr x) (.inr l) (.inr m) hl hm)⟩
  · rintro ⟨h₁, h₂⟩ (x | x) (l | l) (m | m) hl hm <;>
      simp only [join, joinReg] at hl hm
    · exact congrArg _ (h₁ x l m hl hm)
    · exact congrArg _ (h₂ x l m hl hm)

theorem F_join : FAt (join s₁ s₂) t ↔ FAt s₁ t ∧ FAt s₂ t := by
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

theorem S_join : SAt (join s₁ s₂) t ↔ SAt s₁ t ∧ SAt s₂ t := by
  constructor
  · intro h
    exact ⟨fun x l hx => h (.inl x) (.inl l) hx, fun x l hx => h (.inr x) (.inr l) hx⟩
  · rintro ⟨h₁, h₂⟩ (x | x) (l | l) h <;> simp only [join, joinReg] at h ⊢
    · exact h₁ x l h
    · exact h₂ x l h

end Join

/-- The empty registration: no possibilities. Every replay-indexed condition holds, O fails. -/
abbrev nil : System := ⟨Empty, Empty, fun _ _ _ => False⟩

theorem nil_O : ¬ CondO nil := fun ⟨a, _, _⟩ => a.elim
theorem nil_R : RAt nil 0 := fun x => x.elim
theorem nil_A : AAt nil 0 := ⟨[], fun x => x.elim⟩
theorem nil_C : CAt nil 0 := fun x => x.elim
theorem nil_F : FAt nil 0 := fun x => x.elim
theorem nil_S : SAt nil 0 := fun x => x.elim

/-- Keep a countermodel (`b = false`) or drop it (`b = true`). -/
def pick (b : Bool) (g : System) : System := cond b nil g

section Pick
variable (b : Bool) (g : System)
theorem R_pick : RAt (pick b g) 0 ↔ b = true ∨ RAt g 0 := by cases b <;> simp [pick, nil_R]
theorem A_pick : AAt (pick b g) 0 ↔ b = true ∨ AAt g 0 := by cases b <;> simp [pick, nil_A]
theorem C_pick : CAt (pick b g) 0 ↔ b = true ∨ CAt g 0 := by cases b <;> simp [pick, nil_C]
theorem F_pick : FAt (pick b g) 0 ↔ b = true ∨ FAt g 0 := by cases b <;> simp [pick, nil_F]
theorem S_pick : SAt (pick b g) 0 ↔ b = true ∨ SAt g 0 := by cases b <;> simp [pick, nil_S]
end Pick

/-! Facts about the countermodels of `SixConditions` at replay 0. -/

theorem canon2_O : CondO (canon 2) := (PBirth_canon 2 le_rfl).1
theorem canon2_R : RAt (canon 2) 0 := (PBirth_canon 2 le_rfl).2.1 0
theorem canon2_A : AAt (canon 2) 0 := (PBirth_canon 2 le_rfl).2.2.1 0
theorem canon2_C : CAt (canon 2) 0 := (PBirth_canon 2 le_rfl).2.2.2.1 0
theorem canon2_F : FAt (canon 2) 0 := fun x => ⟨x, rfl⟩
theorem canon2_S : SAt (canon 2) 0 := (PBirth_canon 2 le_rfl).2.2.2.2.2 0

theorem mR_R : ¬ RAt mR 0 := fun h => Bool.false_ne_true (h false true 0 rfl rfl)
theorem mR_A : AAt mR 0 := independence_R.2.2.1 0
theorem mR_C : CAt mR 0 := independence_R.2.2.2.1 0
theorem mR_F : FAt mR 0 := independence_R.2.2.2.2.1 0
theorem mR_S : SAt mR 0 := independence_R.2.2.2.2.2.1 0

theorem mA_R : RAt mA 0 := independence_A.2.1 0
theorem mA_A : ¬ AAt mA 0 := by
  rintro ⟨L, hL⟩
  obtain ⟨B, hB⟩ := list_bound L
  have := hB B (hL B B rfl)
  omega
theorem mA_C : CAt mA 0 := independence_A.2.2.2.1 0
theorem mA_F : FAt mA 0 := independence_A.2.2.2.2.1 0
theorem mA_S : SAt mA 0 := independence_A.2.2.2.2.2.1 0

theorem mC_R : RAt mC 0 := independence_C.2.1 0
theorem mC_A : AAt mC 0 := independence_C.2.2.1 0
theorem mC_C : ¬ CAt mC 0 := fun h =>
  absurd (h false 0 1 (by simp) (by simp)) (by decide)
theorem mC_F : FAt mC 0 := independence_C.2.2.2.2.1 0
theorem mC_S : SAt mC 0 := independence_C.2.2.2.2.2.1 0

theorem mF_R : RAt mF 0 := independence_F.2.1 0
theorem mF_A : AAt mF 0 := independence_F.2.2.1 0
theorem mF_C : CAt mF 0 := independence_F.2.2.2.1 0
theorem mF_F : ¬ FAt mF 0 := fun h => by
  obtain ⟨l, hl⟩ := h true
  simp at hl
theorem mF_S : SAt mF 0 := independence_F.2.2.2.2.2.2.1 0

theorem mS_R : RAt mS 0 := independence_S.2.1 0
theorem mS_A : AAt mS 0 := independence_S.2.2.1 0
theorem mS_C : CAt mS 0 := independence_S.2.2.2.1 0
theorem mS_F : FAt mS 0 := independence_S.2.2.2.2.1 0
theorem mS_S : ¬ SAt mS 0 := fun h => by
  have := h false false (by decide)
  revert this; decide

/-- With O: drop each countermodel whose condition should hold, keep the others. -/
def withO (r a c f p : Bool) : System :=
  join (canon 2) (join (pick r mR) (join (pick a mA) (join (pick c mC)
    (join (pick f mF) (pick p mS)))))

theorem withO_O (r a c f p : Bool) : CondO (withO r a c f p) := O_join _ _ canon2_O

theorem withO_R (r a c f p : Bool) : RAt (withO r a c f p) 0 ↔ r = true := by
  simp [withO, R_join, R_pick, canon2_R, mR_R, mA_R, mC_R, mF_R, mS_R]
theorem withO_A (r a c f p : Bool) : AAt (withO r a c f p) 0 ↔ a = true := by
  simp [withO, A_join, A_pick, canon2_A, mR_A, mA_A, mC_A, mF_A, mS_A]
theorem withO_C (r a c f p : Bool) : CAt (withO r a c f p) 0 ↔ c = true := by
  simp [withO, C_join, C_pick, canon2_C, mR_C, mA_C, mC_C, mF_C, mS_C]
theorem withO_F (r a c f p : Bool) : FAt (withO r a c f p) 0 ↔ f = true := by
  simp [withO, F_join, F_pick, canon2_F, mR_F, mA_F, mC_F, mF_F, mS_F]
theorem withO_S (r a c f p : Bool) : SAt (withO r a c f p) 0 ↔ p = true := by
  simp [withO, S_join, S_pick, canon2_S, mR_S, mA_S, mC_S, mF_S, mS_S]

/-- One possibility, never registered: R, A, C hold; O and F fail. -/
abbrev uNone : System := ⟨Unit, Unit, fun _ _ _ => False⟩
/-- One possibility carrying two marks: R, A, F hold; O and C fail. -/
abbrev uTwo : System := ⟨Unit, Bool, fun _ _ _ => True⟩
/-- One possibility carrying every mark: R, F hold; O, A and C fail. -/
abbrev uAll : System := ⟨Unit, Nat, fun _ _ _ => True⟩

theorem unit_O {Λ : Type} (r : Unit → Λ → Nat → Prop) : ¬ CondO ⟨Unit, Λ, r⟩ :=
  fun ⟨_, _, h⟩ => h rfl

theorem ok_imp_realised {v : Fin 5 → Bool} (hok : okb v = true) : Realised v := by
  have key : ∀ a b c d e : Bool, (a || (b && (!d || c) && (d || e))) = true →
      a = true ∨ (a = false ∧ b = true ∧ ((c = true ∧ d = true) ∨ (d = false ∧ e = true))) := by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
  rcases key _ _ _ _ _ hok with h0 | ⟨h0, h1, ⟨h2, h3⟩ | ⟨h3, h4⟩⟩
  · refine ⟨withO (v 1) (v 2) (v 3) (v 4) true, 0, ?_, withO_R .., withO_A .., withO_C ..,
      withO_F ..⟩
    simp [h0, withO_O]
  · cases h4 : v 4
    · refine ⟨uNone, 0, ?_⟩
      refine ⟨by simp [h0, unit_O], by simp [h1, RAt], ⟨fun _ => h2, fun _ => ⟨[], fun _ _ h => False.elim h⟩⟩,
        by simp [h3, CAt], by simp [h4, FAt]⟩
    · refine ⟨nil, 0, ?_⟩
      exact ⟨by simp [h0, nil_O], by simp [h1, nil_R], by simp [h2, nil_A], by simp [h3, nil_C],
        by simp [h4, nil_F]⟩
  · cases h2 : v 2
    · refine ⟨uAll, 0, by simp [h0, unit_O], by simp [h1, RAt], ?_, ?_, by simp [h4, FAt]⟩
      · simp only [h2, Bool.false_eq_true, iff_false]
        rintro ⟨L, hL⟩
        obtain ⟨B, hB⟩ := list_bound L
        have := hB B (hL () B trivial)
        omega
      · simp only [h3, Bool.false_eq_true, iff_false]
        intro h
        exact absurd (h () 0 1 trivial trivial) (by decide)
    · refine ⟨uTwo, 0, by simp [h0, unit_O], by simp [h1, RAt], ?_, ?_, by simp [h4, FAt]⟩
      · simp only [h2, iff_true]
        exact ⟨[false, true], fun _ l _ => by cases l <;> simp⟩
      · simp only [h3, Bool.false_eq_true, iff_false]
        intro h
        exact Bool.false_ne_true (h () false true trivial trivial)

/-- **The realised statuses.** A status vector is realised exactly when it passes `okb`. -/
theorem realised_iff_ok (v : Fin 5 → Bool) : Realised v ↔ okb v = true :=
  ⟨realised_imp_ok, ok_imp_realised⟩

def realisedSet : Finset (Fin 5 → Bool) := Finset.univ.filter (fun v => okb v = true)

theorem mem_realisedSet {v : Fin 5 → Bool} : v ∈ realisedSet ↔ Realised v := by
  simp [realisedSet, realised_iff_ok]

/-- **Exactly 20 statuses are realised**: 16 with O, 4 without. -/
theorem card_realised : realisedSet.card = 20 := by decide

theorem card_realised_split :
    (realisedSet.filter (fun v => v 0 = true)).card = 16 ∧
      (realisedSet.filter (fun v => v 0 = false)).card = 4 := by decide

/-! ## The carrier count -/

/-- `n` two-state modes keep every required distinction: some record of the status in `n`
two-state modes is injective on the realised statuses. -/
def Preserves (n : Nat) : Prop :=
  ∃ E : (Fin 5 → Bool) → (Fin n → Bool), Set.InjOn E {v | Realised v}

/-- Injective on the realised statuses into `n` modes with `q` states each forces `20 ≤ qⁿ`. -/
theorem twenty_le_pow {n q : Nat} (E : (Fin 5 → Bool) → (Fin n → Fin q))
    (hE : Set.InjOn E {v | Realised v}) : 20 ≤ q ^ n := by
  have h := Finset.card_le_card_of_injOn E (s := realisedSet) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun a ha b hb hab => hE (mem_realisedSet.1 ha) (mem_realisedSet.1 hb) hab)
  rwa [card_realised, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h

/-- **Lower bound, injectivity only.** Any record in two-state modes that keeps the realised
statuses apart has at least five modes. -/
theorem lower_bound {n : Nat} (E : (Fin 5 → Bool) → (Fin n → Bool))
    (hE : Set.InjOn E {v | Realised v}) : 5 ≤ n := by
  let e : (Fin n → Bool) ≃ (Fin n → Fin 2) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm
  have h := twenty_le_pow (fun v => e (E v)) (fun a ha b hb hab => hE ha hb (e.injective hab))
  by_contra hn
  have : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Fewer than five modes lose a required distinction.** -/
theorem lose_distinction {n : Nat} (hn : n < 5) (E : (Fin 5 → Bool) → (Fin n → Bool)) :
    ∃ v w, Realised v ∧ Realised w ∧ v ≠ w ∧ E v = E w := by
  by_contra h
  have := lower_bound E (fun v hv w hw hvw => by
    by_contra hne; exact h ⟨v, w, hv, hw, hne, hvw⟩)
  omega

/-- **Five modes suffice**: one mode per single-replay condition. -/
theorem five_suffice : Preserves 5 := ⟨id, fun _ _ _ _ h => h⟩

/-- **n* = 5.** -/
theorem nstar_eq_five : sInf {n | Preserves n} = 5 :=
  le_antisymm (Nat.sInf_le five_suffice)
    (le_csInf ⟨5, five_suffice⟩ fun _ ⟨E, hE⟩ => lower_bound E hE)

/-- The injectivity-only bound needs two-state modes: three three-state modes keep all 20
statuses apart. -/
theorem three_ternary_modes_suffice :
    ∃ E : (Fin 5 → Bool) → (Fin 3 → Fin 3), Set.InjOn E {v | Realised v} := by
  have hc : Fintype.card realisedSet ≤ Fintype.card (Fin 3 → Fin 3) := by
    simp [card_realised]
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  classical
  refine ⟨fun v => if h : v ∈ realisedSet then g ⟨v, h⟩ else fun _ => 0, ?_⟩
  intro a ha b hb hab
  have ha' := mem_realisedSet.2 ha
  have hb' := mem_realisedSet.2 hb
  simp only [ha', hb', dite_true] at hab
  exact congrArg Subtype.val (g.injective hab)

/-! ## Mode-local records

A mode-local record assigns each mode to one condition and lets the mode's state depend only on
that condition's truth value (changing one condition's status changes only its own modes). -/

structure LocalRecord (n q : Nat) where
  owner : Fin n → Fin 5
  state : Fin n → Bool → Fin q

def LocalRecord.enc {n q : Nat} (L : LocalRecord n q) (v : Fin 5 → Bool) : Fin n → Fin q :=
  fun m => L.state m (v (L.owner m))

/-- Each of the five conditions can be flipped alone between two realised statuses. -/
theorem flip_realised (i : Fin 5) :
    Realised (fun _ => true) ∧ Realised (Function.update (fun _ => true) i false) := by
  refine ⟨ok_imp_realised (by decide), ok_imp_realised ?_⟩
  revert i; decide

/-- **Lower bound, mode-local.** A mode-local record keeping the realised statuses apart has at
least five modes, whatever the number of states per mode. -/
theorem local_lower_bound {n q : Nat} (L : LocalRecord n q)
    (hE : Set.InjOn L.enc {v | Realised v}) : 5 ≤ n := by
  have hsurj : Function.Surjective L.owner := by
    intro i
    by_contra hi
    simp only [not_exists] at hi
    obtain ⟨h1, h2⟩ := flip_realised i
    have heq : L.enc (fun _ => true) = L.enc (Function.update (fun _ => true) i false) := by
      funext m
      simp [LocalRecord.enc, Function.update_of_ne (hi m)]
    have := congrFun (hE h1 h2 heq) i
    simp at this
  simpa using Fintype.card_le_of_surjective _ hsurj

/-- Five mode-local two-state modes suffice. -/
theorem local_five_suffice :
    ∃ L : LocalRecord 5 2, Set.InjOn L.enc {v | Realised v} := by
  refine ⟨⟨id, fun _ b => if b then 1 else 0⟩, fun v _ w _ h => funext fun i => ?_⟩
  have := congrFun h i
  simp only [LocalRecord.enc, id] at this
  cases hv : v i <;> cases hw : w i <;> simp_all

/-! ## Counting S as well gives six -/

/-- `v` is the status `(O, R, A, C, F, S)` of `s` at replay `t` (S relates `t` and `t + 1`). -/
def Realises6 (s : System) (t : Nat) (v : Fin 6 → Bool) : Prop :=
  (CondO s ↔ v 0 = true) ∧ (RAt s t ↔ v 1 = true) ∧ (AAt s t ↔ v 2 = true) ∧
    (CAt s t ↔ v 3 = true) ∧ (FAt s t ↔ v 4 = true) ∧ (SAt s t ↔ v 5 = true)

def Realised6 (v : Fin 6 → Bool) : Prop := ∃ (s : System) (t : Nat), Realises6 s t v

/-- All 32 six-vectors with O are realised, and so is the all-true-but-O vector. -/
def some6 : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun v => v 0 || (v 1 && v 2 && v 3 && v 4 && v 5))

theorem card_some6 : some6.card = 33 := by decide

theorem realised6_of_some6 {v : Fin 6 → Bool} (hv : v ∈ some6) : Realised6 v := by
  simp only [some6, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    Bool.and_eq_true] at hv
  rcases hv with h0 | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · exact ⟨withO (v 1) (v 2) (v 3) (v 4) (v 5), 0, by simp [h0, withO_O], withO_R .., withO_A ..,
      withO_C .., withO_F .., withO_S ..⟩
  · by_cases h0 : v 0 = true
    · exact ⟨withO (v 1) (v 2) (v 3) (v 4) (v 5), 0, by simp [h0, withO_O], withO_R ..,
        withO_A .., withO_C .., withO_F .., withO_S ..⟩
    · exact ⟨nil, 0, by simp [h0, nil_O], by simp [h1, nil_R], by simp [h2, nil_A],
        by simp [h3, nil_C], by simp [h4, nil_F], by simp [h5, nil_S]⟩

/-- **With S counted, six two-state modes are needed.** -/
theorem six_with_persistence {n : Nat} (E : (Fin 6 → Bool) → (Fin n → Bool))
    (hE : Set.InjOn E {v | Realised6 v}) : 6 ≤ n := by
  have h := Finset.card_le_card_of_injOn E (s := some6) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun a ha b hb hab => hE (realised6_of_some6 ha) (realised6_of_some6 hb) hab)
  rw [card_some6, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  by_contra hn
  have : 2 ^ n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem flip6_mem : ∀ i : Fin 6, Function.update (fun _ => true) i false ∈ some6 := by decide

structure LocalRecord6 (n q : Nat) where
  owner : Fin n → Fin 6
  state : Fin n → Bool → Fin q

def LocalRecord6.enc {n q : Nat} (L : LocalRecord6 n q) (v : Fin 6 → Bool) : Fin n → Fin q :=
  fun m => L.state m (v (L.owner m))

/-- **With S counted, six mode-local modes are needed**, whatever the states per mode. -/
theorem local_six_with_persistence {n q : Nat} (L : LocalRecord6 n q)
    (hE : Set.InjOn L.enc {v | Realised6 v}) : 6 ≤ n := by
  have hsurj : Function.Surjective L.owner := by
    intro i
    by_contra hi
    simp only [not_exists] at hi
    have h1 : Realised6 (fun _ => true) := realised6_of_some6 (by decide)
    have h2 : Realised6 (Function.update (fun _ => true) i false) :=
      realised6_of_some6 (flip6_mem i)
    have heq : L.enc (fun _ => true) = L.enc (Function.update (fun _ => true) i false) := by
      funext m
      simp [LocalRecord6.enc, Function.update_of_ne (hi m)]
    have := congrFun (hE h1 h2 heq) i
    simp at this
  simpa using Fintype.card_le_of_surjective _ hsurj

/-- S is the condition excluded from the snapshot (restated from `RoleSplit`). -/
theorem S_excluded : ¬ ToE.RoleSplit.SingleReplay ToE.RoleSplit.condS :=
  ToE.RoleSplit.S_not_single_replay

end ToE.CarrierDistinctions
