import Mathlib
import RoleSplit
import NewLaws
import AnomalyForcesFive
import ExteriorBound

/-!
# Step 14: can the carrier size five be derived?

Law L1 postulates five carrier modes, and `SixConditions.carrier_size_not_forced` shows the six
registration conditions do not fix the size of the possibility set Ω. This file tests three
routes to the number five and proves what each one gives.

## Route (a): one carrier mode per single-replay role

* `single_replay_iff`: among the six conditions (indexed O, R, A, C, F, S as in `NewLaws`), a
  condition is single-replay exactly when it is not S.
* `single_replay_eq_snapshotRoles`, `single_replay_count`: the single-replay conditions are
  exactly `NewLaws.snapshotRoles`, and there are five of them.
* `modes_card`: any carrier whose modes correspond one to one with the single-replay roles has
  exactly five modes.
* `support_count`, `dynamical_count`: with the marks-in-use arena (`RoleSplit.ImageDetermined`)
  the five split 2 + 3, and these are exactly `NewLaws.supportRoles` and `NewLaws.dynamicalRoles`.
* `symSupport_count`, `symDynamical_count`: with the symmetric arena (marks in use and
  possibilities in use) the five split 3 + 2 the other way round (support {O, A, F}). So the
  unordered block sizes {3, 2} are the same under both arenas (`blocks_both_arenas`), and both
  orders are free of the cubic anomaly (`typing_blocks_anomaly_free`).
What route (a) does not do: it counts the registration roles. That a carrier mode *is* a
single-replay role (the existence of the bijection assumed in `modes_card`) is the content of
L1. Nothing about Ω forces it: the size of Ω is free (`carrier_size_not_forced`), so the five
cannot come from Ω.

## Route (b): least chiral anomaly-free matter over all carriers

Matter is built from exterior powers ΛᵏF, 1 ≤ k ≤ N − 1, of an N-mode carrier F, with
multiplicity (the encoding of `ExteriorBound`: a list of k's, chirality is "not a permutation of
its conjugate", the cubic anomaly coefficients enter through A with A 1 = 1, A 2 = N − 4,
A (N − 1) = −1, A (N − 2) = −(N − 4)).
* `no_chiral_two`, `no_chiral_three`, `no_chiral_four`: for N = 2, 3, 4 every anomaly-free
  content is a permutation of its conjugate (N = 2 without using A).
* `five_bound`: for N = 5 every chiral anomaly-free content has dimension at least 15.
* `least_chiral_exterior`: for every N ≥ 3 and every chiral anomaly-free content,
  dimension ≥ 15, and dimension 15 forces N = 5 (using `ExteriorBound.exterior_bound` for N ≥ 6).
* `five_attains`: N = 5 attains 15 with Λ²F ⊕ Λ⁴F (= Λ²F ⊕ F*).
* `carrier_forced_by_least_matter`: the two together; the least chiral anomaly-free matter
  content over all carriers exists only on a five-mode carrier.
This route uses no role typing and no "one copy of F*" premise.

Each premise of route (b) is necessary (countermodels):
* `minimality_needed`: without minimality, every N ≥ 5 carries the chiral anomaly-free content
  Λ²F ⊕ (N − 4)F*.
* `chirality_needed`: without chirality, N = 4 carries the anomaly-free Λ²F of dimension 6 < 15.
* `anomaly_needed`: without anomaly freedom, N = 3 carries the chiral F of dimension 3 < 15.

## Route (c): AnomalyForcesFive

`AnomalyForcesFive.dim_forced` derives {p, s} = {3, 2} from two non-abelian blocks (one of size
≥ 3) and anomaly freedom of exactly one Λ²F and one F*. The one-copy premise is equivalent to
N = 5 (`general_family_anomaly_free`), so on its own route (c) restates the number. Its premises
are replaced here: the 3 + 2 block sizes come from route (a) (`blocks_both_arenas`), and the
one-copy premise from route (b) (minimality). `five_three_ways` collects the agreement.

## Verdict

Five is derived, not postulated, by route (b), from: (i) matter is exterior powers of the
carrier with multiplicity; (ii) chirality; (iii) cubic anomaly freedom, with A 1 and A 2 from
`AnomalyForcesFive.lam2_identity` and A (N − 1), A (N − 2) by conjugation (cited, not
formalised); (iv) minimality of the matter content over carriers. Each is necessary. Route (a)
gives an independent count of five that agrees, but only under L1's identification of modes
with single-replay roles, which remains a premise. Physical truth is not proved.
-/

namespace ToE.CarrierCount

open ToE.SixConditions ToE.RoleSplit

/-! ## Route (a): the single-replay roles -/

/-- The six conditions, indexed O, R, A, C, F, S (the indexing of `NewLaws`). -/
def cond : Fin 6 → Cond := ![condO, condR, condA, condC, condF, condS]

theorem single_replay_iff (i : Fin 6) : SingleReplay (cond i) ↔ i ≠ 5 := by
  fin_cases i
  · exact ⟨fun _ => by decide, fun _ => single_replay_O⟩
  · exact ⟨fun _ => by decide, fun _ => single_replay_R⟩
  · exact ⟨fun _ => by decide, fun _ => single_replay_A⟩
  · exact ⟨fun _ => by decide, fun _ => single_replay_C⟩
  · exact ⟨fun _ => by decide, fun _ => single_replay_F⟩
  · exact ⟨fun h => absurd h S_not_single_replay, fun h => absurd rfl h⟩

theorem single_replay_eq_snapshotRoles :
    {i : Fin 6 | SingleReplay (cond i)} = ↑ToE.NewLaws.snapshotRoles := by
  ext i
  simp [single_replay_iff, ToE.NewLaws.snapshotRoles]

theorem single_replay_count : Nat.card {i : Fin 6 // SingleReplay (cond i)} = 5 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight single_replay_iff), Nat.card_eq_fintype_card]
  decide

/-- A carrier whose modes correspond one to one with the single-replay roles has five modes. -/
theorem modes_card (M : Type) (e : M ≃ {i : Fin 6 // SingleReplay (cond i)}) :
    Nat.card M = 5 := by
  rw [Nat.card_congr e, single_replay_count]

theorem support_iff (i : Fin 6) :
    (SingleReplay (cond i) ∧ ImageDetermined (cond i)) ↔ i ∈ ToE.NewLaws.supportRoles := by
  fin_cases i
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_O, image_determined_O⟩⟩
  · exact ⟨fun h => absurd h.2 R_not_image_determined, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_A, image_determined_A⟩⟩
  · exact ⟨fun h => absurd h.2 C_not_image_determined, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h.2 F_not_image_determined, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h.1 S_not_single_replay, fun h => absurd h (by decide)⟩

theorem dynamical_iff (i : Fin 6) :
    (SingleReplay (cond i) ∧ ¬ ImageDetermined (cond i)) ↔ i ∈ ToE.NewLaws.dynamicalRoles := by
  fin_cases i
  · exact ⟨fun h => absurd image_determined_O h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_R, R_not_image_determined⟩⟩
  · exact ⟨fun h => absurd image_determined_A h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_C, C_not_image_determined⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_F, F_not_image_determined⟩⟩
  · exact ⟨fun h => absurd h.1 S_not_single_replay, fun h => absurd h (by decide)⟩

theorem support_count :
    Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ ImageDetermined (cond i)} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight support_iff), Nat.card_eq_fintype_card]
  decide

theorem dynamical_count :
    Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ ¬ ImageDetermined (cond i)} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight dynamical_iff), Nat.card_eq_fintype_card]
  decide

/-! ### The symmetric arena -/

/-- Truth at replay t is fixed by the marks in use and the possibilities in use at t. -/
def SymArenaDetermined (P : Cond) : Prop :=
  ∀ (Ω Λ : Type) (r r' : Ω → Λ → Nat → Prop) (t : Nat),
    (∀ l, (∃ x, r x l t) ↔ (∃ x, r' x l t)) → (∀ x, (∃ l, r x l t) ↔ (∃ l, r' x l t)) →
    (P ⟨Ω, Λ, r⟩ t ↔ P ⟨Ω, Λ, r'⟩ t)

theorem symArena_O : SymArenaDetermined condO := fun _ _ _ _ _ _ _ => Iff.rfl

theorem symArena_A : SymArenaDetermined condA :=
  fun Ω Λ r r' t h _ => image_determined_A Ω Λ r r' t h

theorem symArena_F : SymArenaDetermined condF := by
  intro Ω Λ r r' t _ h
  exact ⟨fun hF x => (h x).1 (hF x), fun hF x => (h x).2 (hF x)⟩

theorem R_not_symArena : ¬ SymArenaDetermined condR := by
  intro h
  have key := h Bool Bool (fun x l _ => l = x)
    (fun x l _ => l = false ∨ (x = true ∧ l = true)) 0
    (by intro l; cases l <;> simp) (by intro x; cases x <;> simp)
  have hR : condR ⟨Bool, Bool, fun x l _ => l = x⟩ 0 := fun _ _ _ hx hy => hx.symm.trans hy
  have := (key.1 hR) false true false (by simp) (by simp)
  exact absurd this (by decide)

theorem C_not_symArena : ¬ SymArenaDetermined condC := by
  intro h
  have key := h Bool Bool (fun x l _ => l = x) (fun x l _ => x = false ∨ l = true) 0
    (by intro l; cases l <;> simp) (by intro x; cases x <;> simp)
  have hC : condC ⟨Bool, Bool, fun x l _ => l = x⟩ 0 := fun _ _ _ hl hm => hl.trans hm.symm
  have := (key.1 hC) false false true (by simp) (by simp)
  exact absurd this (by decide)

theorem symSupport_iff (i : Fin 6) :
    (SingleReplay (cond i) ∧ SymArenaDetermined (cond i)) ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  fin_cases i
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_O, symArena_O⟩⟩
  · exact ⟨fun h => absurd h.2 R_not_symArena, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_A, symArena_A⟩⟩
  · exact ⟨fun h => absurd h.2 C_not_symArena, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_F, symArena_F⟩⟩
  · exact ⟨fun h => absurd h.1 S_not_single_replay, fun h => absurd h (by decide)⟩

theorem symDynamical_iff (i : Fin 6) :
    (SingleReplay (cond i) ∧ ¬ SymArenaDetermined (cond i)) ↔
      i ∈ ({1, 3} : Finset (Fin 6)) := by
  fin_cases i
  · exact ⟨fun h => absurd symArena_O h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_R, R_not_symArena⟩⟩
  · exact ⟨fun h => absurd symArena_A h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨single_replay_C, C_not_symArena⟩⟩
  · exact ⟨fun h => absurd symArena_F h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h.1 S_not_single_replay, fun h => absurd h (by decide)⟩

theorem symSupport_count :
    Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ SymArenaDetermined (cond i)} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight symSupport_iff), Nat.card_eq_fintype_card]
  decide

theorem symDynamical_count :
    Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ ¬ SymArenaDetermined (cond i)} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight symDynamical_iff), Nat.card_eq_fintype_card]
  decide

/-- Under either arena the single-replay roles split into blocks of sizes 3 and 2. -/
theorem blocks_both_arenas :
    (Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ ¬ ImageDetermined (cond i)} = 3 ∧
      Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ ImageDetermined (cond i)} = 2) ∧
    (Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ SymArenaDetermined (cond i)} = 3 ∧
      Nat.card {i : Fin 6 // SingleReplay (cond i) ∧ ¬ SymArenaDetermined (cond i)} = 2) :=
  ⟨⟨dynamical_count, support_count⟩, ⟨symSupport_count, symDynamical_count⟩⟩

/-- Both orders of the role blocks are free of the cubic anomaly for Λ²F ⊕ F*. -/
theorem typing_blocks_anomaly_free :
    ToE.AnomalyForcesFive.AnomalyFree 3 2 ∧ ToE.AnomalyForcesFive.AnomalyFree 2 3 :=
  ⟨ToE.AnomalyForcesFive.three_two_anomaly_free,
    ⟨ToE.AnomalyForcesFive.three_two_anomaly_free.2,
      ToE.AnomalyForcesFive.three_two_anomaly_free.1⟩⟩

/-! ## Route (b): least chiral anomaly-free exterior matter -/

open ToE.ExteriorBound

/-- The cubic anomaly coefficients used by `ExteriorBound`. -/
def CubicValues (N : ℕ) (A : ℕ → ℤ) : Prop :=
  A 1 = 1 ∧ A (N - 1) = -1 ∧ A 2 = (N : ℤ) - 4 ∧ A (N - 2) = -((N : ℤ) - 4)

/-- Every power in the content is proper: 1 ≤ k ≤ N − 1. -/
def InRange (N : ℕ) (c : List ℕ) : Prop := ∀ k ∈ c, 1 ≤ k ∧ k ≤ N - 1

def Chiral (N : ℕ) (c : List ℕ) : Prop := ¬ c.Perm (conj N c)

def ChiralAF (N : ℕ) (A : ℕ → ℤ) (c : List ℕ) : Prop :=
  InRange N c ∧ Chiral N c ∧ anomaly A c = 0

theorem sum_map_eq {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (g : ℕ → M) (c : List ℕ)
    (h : ∀ k ∈ c, k ∈ S) : (c.map g).sum = ∑ k ∈ S, c.count k • g k := by
  rw [Finset.sum_list_map_count]
  apply Finset.sum_subset
  · intro k hk; exact h k (List.mem_toFinset.1 hk)
  · intro k _ hk
    rw [List.count_eq_zero.2 (fun h' => hk (List.mem_toFinset.2 h')), zero_smul]

/-- A content whose multiplicities are invariant under k ↦ N − k is self-conjugate. -/
theorem perm_of_balanced (N : ℕ) (c : List ℕ) (hc : InRange N c)
    (hbal : ∀ k, 1 ≤ k → k ≤ N - 1 → c.count k = c.count (N - k)) : c.Perm (conj N c) := by
  rw [List.perm_iff_count]
  intro a
  have hm : (conj N c).count a = c.countP (fun x => (N - x) == a) := by
    simp only [conj, List.count, List.countP_map]; rfl
  rw [hm]
  by_cases ha : 1 ≤ a ∧ a ≤ N - 1
  · rw [hbal a ha.1 ha.2, List.count]
    apply List.countP_congr
    intro x hx
    have := hc x hx
    simp only [beq_iff_eq]
    omega
  · rw [List.count_eq_zero.2 (fun h => ha (hc a h)), eq_comm, List.countP_eq_zero]
    intro x hx
    have := hc x hx
    simp only [beq_iff_eq]
    omega

theorem no_chiral_two (c : List ℕ) (hc : InRange 2 c) : ¬ Chiral 2 c := by
  intro hch
  apply hch
  apply perm_of_balanced 2 c hc
  intro k h1 h2
  have : k = 1 := by omega
  subst this; rfl

theorem no_chiral_three (A : ℕ → ℤ) (hv : CubicValues 3 A) (c : List ℕ) (hc : InRange 3 c)
    (hA : anomaly A c = 0) : ¬ Chiral 3 c := by
  obtain ⟨h1, hN1, -, -⟩ := hv
  norm_num at hN1
  have hS : ∀ k ∈ c, k ∈ ({1, 2} : Finset ℕ) := by
    intro k hk; have := hc k hk; simp; omega
  rw [anomaly, sum_map_eq _ A c hS] at hA
  simp [h1, hN1] at hA
  intro hch; apply hch
  apply perm_of_balanced 3 c hc
  intro k hk1 hk2
  interval_cases k
  · simp; omega
  · simp; omega

theorem no_chiral_four (A : ℕ → ℤ) (hv : CubicValues 4 A) (c : List ℕ) (hc : InRange 4 c)
    (hA : anomaly A c = 0) : ¬ Chiral 4 c := by
  obtain ⟨h1, hN1, h2, -⟩ := hv
  norm_num at hN1 h2
  have hS : ∀ k ∈ c, k ∈ ({1, 2, 3} : Finset ℕ) := by
    intro k hk; have := hc k hk; simp; omega
  rw [anomaly, sum_map_eq _ A c hS] at hA
  simp [h1, hN1, h2] at hA
  intro hch; apply hch
  apply perm_of_balanced 4 c hc
  intro k hk1 hk2
  interval_cases k
  · simp; omega
  · simp
  · simp; omega

theorem five_bound (A : ℕ → ℤ) (hv : CubicValues 5 A) (c : List ℕ) (h : ChiralAF 5 A c) :
    15 ≤ dim 5 c := by
  obtain ⟨hc, hch, hA⟩ := h
  obtain ⟨h1, hN1, h2, hN2⟩ := hv
  norm_num at hN1 h2 hN2
  have hS : ∀ k ∈ c, k ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro k hk; have := hc k hk; simp; omega
  rw [anomaly, sum_map_eq _ A c hS] at hA
  simp [h1, hN1, h2, hN2] at hA
  rw [dim, sum_map_eq _ _ c hS]
  simp [Nat.choose]
  have hnb : ¬ (c.count 1 = c.count 4 ∧ c.count 2 = c.count 3) := by
    rintro ⟨e1, e2⟩
    apply hch
    apply perm_of_balanced 5 c hc
    intro k hk1 hk2
    interval_cases k <;> simp <;> omega
  omega

/-- **Least matter selects five.** For every carrier size N ≥ 3, a chiral anomaly-free exterior
content has dimension at least 15, and dimension 15 occurs only for N = 5. -/
theorem least_chiral_exterior (N : ℕ) (hN : 3 ≤ N) (A : ℕ → ℤ) (hv : CubicValues N A)
    (c : List ℕ) (h : ChiralAF N A c) : 15 ≤ dim N c ∧ (dim N c = 15 → N = 5) := by
  obtain h3 | h4 | h5 | h6 : N = 3 ∨ N = 4 ∨ N = 5 ∨ 6 ≤ N := by omega
  · subst h3; exact absurd h.2.1 (no_chiral_three A hv c h.1 h.2.2)
  · subst h4; exact absurd h.2.1 (no_chiral_four A hv c h.1 h.2.2)
  · subst h5; exact ⟨five_bound A hv c h, fun _ => rfl⟩
  · have := exterior_bound N h6 A hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 c h.1 h.2.1 h.2.2
    exact ⟨by omega, fun e => by omega⟩

/-- N = 5 attains 15 with Λ²F ⊕ Λ⁴F, that is Λ²F ⊕ F*. -/
theorem five_attains (A : ℕ → ℤ) (hv : CubicValues 5 A) :
    ChiralAF 5 A [2, 4] ∧ dim 5 [2, 4] = 15 := by
  obtain ⟨-, hN1, h2, -⟩ := hv
  norm_num at hN1 h2
  refine ⟨⟨?_, ?_, ?_⟩, by decide⟩
  · intro k hk; simp at hk; omega
  · simp only [Chiral, conj]; decide
  · simp [anomaly, hN1, h2]

/-- Over all carriers, with the cubic coefficients of each SU(N), the least chiral anomaly-free
exterior matter lives only on a five-mode carrier. -/
theorem carrier_forced_by_least_matter (A : ℕ → ℕ → ℤ) (hv : ∀ N, CubicValues N (A N)) :
    (∀ N, 3 ≤ N → ∀ c, ChiralAF N (A N) c → 15 ≤ dim N c ∧ (dim N c = 15 → N = 5)) ∧
    ∃ c, ChiralAF 5 (A 5) c ∧ dim 5 c = 15 :=
  ⟨fun N hN c h => least_chiral_exterior N hN (A N) (hv N) c h, ⟨[2, 4], five_attains (A 5) (hv 5)⟩⟩

/-! ### Each premise of route (b) is necessary -/

/-- Without minimality: Λ²F ⊕ (N − 4)F* is chiral and anomaly-free for every N ≥ 5. -/
theorem minimality_needed (N : ℕ) (hN : 5 ≤ N) (A : ℕ → ℤ) (hv : CubicValues N A) :
    ChiralAF N A (2 :: List.replicate (N - 4) (N - 1)) := by
  obtain ⟨-, hN1, h2, -⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.mem_replicate] at hk
    omega
  · intro hp
    have := hp.count_eq 2
    have e1 : N - 1 ≠ 2 := by omega
    have e2 : N - 2 ≠ 2 := by omega
    have e3 : N - (N - 1) ≠ 2 := by omega
    simp [conj, List.count_replicate, e1, e2, e3] at this
  · simp only [anomaly, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate,
      h2, hN1, nsmul_eq_mul]
    push_cast [show 4 ≤ N by omega]
    ring

/-- Without chirality: Λ²F of SU(4) is anomaly-free, of dimension 6 < 15. -/
theorem chirality_needed (A : ℕ → ℤ) (hv : CubicValues 4 A) :
    InRange 4 [2] ∧ anomaly A [2] = 0 ∧ dim 4 [2] = 6 := by
  obtain ⟨-, -, h2, -⟩ := hv
  refine ⟨?_, ?_, by decide⟩
  · intro k hk; simp at hk; omega
  · simp [anomaly, h2]

/-- Without anomaly freedom: F of SU(3) is chiral, of dimension 3 < 15. -/
theorem anomaly_needed : InRange 3 [1] ∧ Chiral 3 [1] ∧ dim 3 [1] = 3 := by
  refine ⟨?_, ?_, by decide⟩
  · intro k hk; simp at hk; omega
  · simp only [Chiral, conj]; decide

/-! ## The three routes agree -/

/-- The single-replay role count, the least-matter carrier and the anomaly block sum are all 5. -/
theorem five_three_ways (A : ℕ → ℕ → ℤ) (hv : ∀ N, CubicValues N (A N)) :
    Nat.card {i : Fin 6 // SingleReplay (cond i)} = 5 ∧
    (∀ N, 3 ≤ N → ∀ c, ChiralAF N (A N) c → dim N c = 15 → N = 5) ∧
    (∀ p s : ℕ, 2 ≤ p → 2 ≤ s → (3 ≤ p ∨ 3 ≤ s) →
      ToE.AnomalyForcesFive.AnomalyFree p s → p + s = 5) :=
  ⟨single_replay_count, fun N hN c h e => (least_chiral_exterior N hN (A N) (hv N) c h).2 e,
    fun p s hp hs h3 hA => by
      rcases ToE.AnomalyForcesFive.dim_forced p s hp hs h3 hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩

end ToE.CarrierCount
