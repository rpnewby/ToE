/-!
# The six conditions: independence and the equivalence P ⇔ Q

Formal setting taken from SIX-CONDITION-LEDGER-THEOREM-20261207-v1.md (D:\ToE\WORK\
native-d3-o22-20261102\execution\r2-source-application-20261112\step8-native-chart-numeric-20261207)
and its enumeration script six_condition_ledger_check.py.

A registration system is a type Ω of possibilities, a type Λ of marks and a relation
`reg x l t`: "at replay t, possibility x carries mark l".

The six conditions (one per generator role):
* O : there are two different possibilities.
* R : registration separates (no two possibilities share a mark at a replay).
* A : finitely many marks are in use at a replay.
* C : registration is single-valued (no possibility carries two marks at a replay).
* F : registration completes (every possibility is registered at a replay).
* S : registration persists (a mark carried at t is carried at t + 1).

Q, the retained finite count, is defined without the conditions: from some replay on, the
registration is the graph of one fixed injective map κ : Ω → Λ whose values lie in a finite
list and which takes at least two values.

Three readings of P are compared:
* `PBirth`  : every replay-indexed condition from birth (the 7 December reading).
* `PAmended`: R, A, C, S from some replay on, F as "complete at some replay" (the book's
  amendment as written, Genesis §1 and Appendix A).
  F is read as the enumeration script reads it: every possibility registered at one single
  replay. The source's "by N" could also be read cumulatively; under S from birth the two agree.
* `P`       : the amendment applied uniformly, so F also holds from some replay on.

Results:
* `independence_*` : for each condition, a system with the other five holding from birth in
  which that condition fails even eventually. So no condition follows from the other five,
  under any of the three readings, and Q fails in each.
* `P_iff_Q`        : P ⇔ Q.
* `PBirth_imp_Q`   : the birth reading is sufficient.
* `Q_not_imp_PBirth`: but not necessary.
* `PAmended_not_imp_Q`: the amendment as written is not sufficient.
* `carrier_size_not_forced`: the conditions fix no ledger size beyond n ≥ 2.

Scope. Q mirrors the six clause by clause (totality F, graph C and S, injectivity R, finite
list A, two values O), so `P_iff_Q` is a characterisation lemma, not independent confirmation.
Given R, C and F at a replay, A amounts to Ω being finite. Independence is proved for this
formalisation of the role texts only.
Only core Lean 4 is used.
-/

set_option linter.unusedSimpArgs false

namespace ToE.SixConditions

structure System where
  Ω : Type
  Λ : Type
  reg : Ω → Λ → Nat → Prop

section Defs
variable (s : System)

def CondO : Prop := ∃ a b : s.Ω, a ≠ b
def RAt (t : Nat) : Prop := ∀ (x y : s.Ω) (l : s.Λ), s.reg x l t → s.reg y l t → x = y
def AAt (t : Nat) : Prop := ∃ L : List s.Λ, ∀ (x : s.Ω) (l : s.Λ), s.reg x l t → l ∈ L
def CAt (t : Nat) : Prop := ∀ (x : s.Ω) (l m : s.Λ), s.reg x l t → s.reg x m t → l = m
def FAt (t : Nat) : Prop := ∀ x : s.Ω, ∃ l : s.Λ, s.reg x l t
def SAt (t : Nat) : Prop := ∀ (x : s.Ω) (l : s.Λ), s.reg x l t → s.reg x l (t + 1)

def Always (p : Nat → Prop) : Prop := ∀ t, p t
def Eventually (p : Nat → Prop) : Prop := ∃ N, ∀ t, N ≤ t → p t
def Sometime (p : Nat → Prop) : Prop := ∃ N, p N

/-- All six from birth; F as "complete at some replay" (the script's reading). -/
def PBirth : Prop :=
  CondO s ∧ Always (RAt s) ∧ Always (AAt s) ∧ Always (CAt s) ∧ Sometime (FAt s) ∧ Always (SAt s)

/-- The book's amendment as written: R, A, C, S from some replay on; F unchanged. -/
def PAmended : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧ Sometime (FAt s) ∧
    Eventually (SAt s)

/-- The amendment applied uniformly: every replay-indexed condition from some replay on. -/
def P : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧ Eventually (FAt s) ∧
    Eventually (SAt s)

/-- Retained finite count, defined without reference to the six conditions. -/
def Q : Prop :=
  ∃ (N : Nat) (κ : s.Ω → s.Λ),
    (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧
    (∃ L : List s.Λ, ∀ x, κ x ∈ L) ∧
    (∃ x y, κ x ≠ κ y)

end Defs

/-! ## P ⇔ Q -/

theorem Q_imp_P (s : System) : Q s → P s := by
  rintro ⟨N, κ, hg, hinj, ⟨L, hL⟩, ⟨x, y, hxy⟩⟩
  refine ⟨⟨x, y, fun h => hxy (h ▸ rfl)⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩⟩
  · intro t ht a b l ha hb
    exact hinj a b (((hg t ht a l).1 ha) ▸ ((hg t ht b l).1 hb))
  · intro t ht
    exact ⟨L, fun a l ha => ((hg t ht a l).1 ha) ▸ hL a⟩
  · intro t ht a l m hl hm
    rw [(hg t ht a l).1 hl, (hg t ht a m).1 hm]
  · intro t ht a
    exact ⟨κ a, (hg t ht a (κ a)).2 rfl⟩
  · intro t ht a l ha
    exact (hg (t + 1) (Nat.le_succ_of_le ht) a l).2 ((hg t ht a l).1 ha)

/-- Core of sufficiency: totality at one replay N, persistence and single-valuedness from N on,
separation and finiteness at N give Q. -/
theorem Q_of_core (s : System) (N : Nat) (hO : CondO s) (hF : FAt s N)
    (hS : ∀ t, N ≤ t → SAt s t) (hC : ∀ t, N ≤ t → CAt s t) (hR : RAt s N) (hA : AAt s N) :
    Q s := by
  classical
  let κ : s.Ω → s.Λ := fun x => Classical.choose (hF x)
  have hκN : ∀ x, s.reg x (κ x) N := fun x => Classical.choose_spec (hF x)
  have hκ : ∀ k x, s.reg x (κ x) (N + k) := by
    intro k
    induction k with
    | zero => exact hκN
    | succ k ih => intro x; exact hS (N + k) (Nat.le_add_right N k) x (κ x) (ih x)
  have hκt : ∀ t, N ≤ t → ∀ x, s.reg x (κ x) t := by
    intro t ht x
    have := hκ (t - N) x
    rwa [Nat.add_sub_cancel' ht] at this
  have hinj : ∀ x y, κ x = κ y → x = y := by
    intro x y h
    have hy : s.reg y (κ x) N := h ▸ hκN y
    exact hR x y (κ x) (hκN x) hy
  obtain ⟨a, b, hab⟩ := hO
  obtain ⟨L, hL⟩ := hA
  refine ⟨N, κ, ?_, hinj, ⟨L, fun x => hL x (κ x) (hκN x)⟩, ⟨a, b, fun h => hab (hinj a b h)⟩⟩
  intro t ht x l
  constructor
  · intro h; exact hC t ht x l (κ x) h (hκt t ht x)
  · intro h; exact h ▸ hκt t ht x

theorem P_imp_Q (s : System) : P s → Q s := by
  rintro ⟨hO, ⟨NR, hR⟩, ⟨NA, hA⟩, ⟨NC, hC⟩, ⟨NF, hF⟩, ⟨NS, hS⟩⟩
  let N := NR + NA + NC + NF + NS
  exact Q_of_core s N hO (hF N (by omega)) (fun t ht => hS t (by omega))
    (fun t ht => hC t (by omega)) (hR N (by omega)) (hA N (by omega))

/-- **The equivalence.** With every replay-indexed condition required from some replay on,
the six conditions hold exactly when the registration is a retained finite count. -/
theorem P_iff_Q (s : System) : P s ↔ Q s := ⟨P_imp_Q s, Q_imp_P s⟩

theorem PBirth_imp_Q (s : System) : PBirth s → Q s := by
  rintro ⟨hO, hR, hA, hC, ⟨N, hF⟩, hS⟩
  exact Q_of_core s N hO hF (fun t _ => hS t) (fun t _ => hC t) (hR N) (hA N)

/-! ## Two readings that fail -/

/-- Reviewer's counterexample of 7 December: Q holds, but R, C and S fail at birth.
At replay 0, `false` carries marks 0 and 1 and `true` carries 0; from replay 1, `false : 0`,
`true : 1`. -/
abbrev birthWobble : System where
  Ω := Bool
  Λ := Nat
  reg x l t := if t = 0 then (x = false ∧ (l = 0 ∨ l = 1)) ∨ (x = true ∧ l = 0)
    else l = (if x then 1 else 0)

theorem Q_birthWobble : Q birthWobble := by
  refine ⟨1, fun x => if x then 1 else 0, ?_, ?_, ⟨[0, 1], ?_⟩, ⟨false, true, by decide⟩⟩
  · intro t ht x l
    have : t ≠ 0 := by omega
    simp [birthWobble, this]
  · intro x y h; cases x <;> cases y <;> simp_all
  · intro x; cases x <;> simp

theorem birthWobble_fails_at_birth :
    ¬ RAt birthWobble 0 ∧ ¬ CAt birthWobble 0 ∧ ¬ SAt birthWobble 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Bool.false_ne_true (h false true 0 (by simp [birthWobble]) (by simp [birthWobble]))
  · exact absurd (h false 0 1 (by simp [birthWobble]) (by simp [birthWobble])) (by decide)
  · have := h true 0 (by simp [birthWobble])
    simp [birthWobble] at this

theorem Q_not_imp_PBirth : ¬ (∀ s : System, Q s → PBirth s) := by
  intro h
  obtain ⟨_, hR, _⟩ := h birthWobble Q_birthWobble
  exact birthWobble_fails_at_birth.1 (hR 0)

theorem PBirth_imp_P (s : System) : PBirth s → P s :=
  fun h => Q_imp_P s (PBirth_imp_Q s h)

theorem Q_imp_PAmended (s : System) : Q s → PAmended s := by
  intro hQ
  obtain ⟨hO, hR, hA, hC, ⟨N, hF⟩, hS⟩ := Q_imp_P s hQ
  exact ⟨hO, hR, hA, hC, ⟨N, hF N (Nat.le_refl N)⟩, hS⟩

/-- The amendment as written is not sufficient: complete at replay 0, then nothing is
registered. R, A, C hold from birth, S from replay 1, F at replay 0; Q fails. -/
abbrev vanish : System where
  Ω := Bool
  Λ := Bool
  reg x l t := t = 0 ∧ l = x

theorem PAmended_vanish : PAmended vanish := by
  refine ⟨⟨false, true, by decide⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · intro t _ x y l hx hy; simp [vanish] at hx hy; rw [← hx.2, ← hy.2]
  · intro t _; exact ⟨[false, true], fun x l _ => by cases l <;> simp⟩
  · intro t _ x l m hl hm; simp [vanish] at hl hm; rw [hl.2, hm.2]
  · intro x; exact ⟨x, by simp [vanish]⟩
  · intro t ht x l h; simp [vanish] at h; omega

theorem PAmended_not_imp_Q : ¬ (∀ s : System, PAmended s → Q s) := by
  intro h
  obtain ⟨N, κ, hg, _⟩ := h vanish PAmended_vanish
  have := (hg (N + 1) (Nat.le_succ N) false (κ false)).2 rfl
  simp [vanish] at this

/-! ## Independence: six countermodels

In each model the other five conditions hold from birth (hence under every reading), the
named condition fails even eventually (hence under every reading), and Q fails. -/

/-- Not O: one possibility. -/
abbrev mO : System where
  Ω := Unit
  Λ := Nat
  reg _ l _ := l = 0

theorem independence_O :
    ¬ CondO mO ∧ Always (RAt mO) ∧ Always (AAt mO) ∧ Always (CAt mO) ∧ Always (FAt mO) ∧
      Always (SAt mO) ∧ ¬ Q mO := by
  have hO : ¬ CondO mO := fun ⟨a, b, h⟩ => h rfl
  exact ⟨hO, fun _ _ _ _ _ _ => rfl, fun _ => ⟨[0], fun _ l h => by simp [mO] at h; simp [h]⟩,
    fun _ _ _ _ hl hm => by simp [mO] at hl hm; rw [hl, hm], fun _ _ => ⟨0, rfl⟩,
    fun _ _ _ h => h, fun hQ => hO (Q_imp_P mO hQ).1⟩

/-- Not R: two possibilities share mark 0. -/
abbrev mR : System where
  Ω := Bool
  Λ := Nat
  reg _ l _ := l = 0

theorem independence_R :
    CondO mR ∧ ¬ Eventually (RAt mR) ∧ Always (AAt mR) ∧ Always (CAt mR) ∧ Always (FAt mR) ∧
      Always (SAt mR) ∧ ¬ Q mR := by
  have hR : ¬ Eventually (RAt mR) := fun ⟨N, h⟩ =>
    Bool.false_ne_true (h N (Nat.le_refl N) false true 0 rfl rfl)
  exact ⟨⟨false, true, by decide⟩, hR, fun _ => ⟨[0], fun _ l h => by simp [mR] at h; simp [h]⟩,
    fun _ _ _ _ hl hm => by simp [mR] at hl hm; rw [hl, hm], fun _ _ => ⟨0, rfl⟩,
    fun _ _ _ h => h, fun hQ => hR (Q_imp_P mR hQ).2.1⟩

/-- Not A: infinitely many possibilities, possibility n carries mark n. -/
abbrev mA : System where
  Ω := Nat
  Λ := Nat
  reg n l _ := l = n

theorem list_bound : ∀ L : List Nat, ∃ B, ∀ x, x ∈ L → x < B := by
  intro L
  induction L with
  | nil => exact ⟨0, fun _ h => by simp at h⟩
  | cons a L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max (a + 1) B, fun x hx => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · omega
    · have := hB x hx; omega

theorem independence_A :
    CondO mA ∧ Always (RAt mA) ∧ ¬ Eventually (AAt mA) ∧ Always (CAt mA) ∧ Always (FAt mA) ∧
      Always (SAt mA) ∧ ¬ Q mA := by
  have hA : ¬ Eventually (AAt mA) := by
    rintro ⟨N, h⟩
    obtain ⟨L, hL⟩ := h N (Nat.le_refl N)
    obtain ⟨B, hB⟩ := list_bound L
    have := hB B (hL B B rfl)
    omega
  exact ⟨⟨0, 1, by decide⟩, fun _ x y l (hx : l = x) (hy : l = y) => hx.symm.trans hy, hA,
    fun _ x l m (hl : l = x) (hm : m = x) => hl.trans hm.symm, fun _ x => ⟨x, rfl⟩,
    fun _ _ _ h => h, fun hQ => hA (Q_imp_P mA hQ).2.2.1⟩

/-- Not C: `false` carries marks 0 and 1, `true` carries 2 and 3. -/
abbrev mC : System where
  Ω := Bool
  Λ := Nat
  reg x l _ := l = (if x then 2 else 0) ∨ l = (if x then 3 else 1)

theorem independence_C :
    CondO mC ∧ Always (RAt mC) ∧ Always (AAt mC) ∧ ¬ Eventually (CAt mC) ∧ Always (FAt mC) ∧
      Always (SAt mC) ∧ ¬ Q mC := by
  have hC : ¬ Eventually (CAt mC) := by
    rintro ⟨N, h⟩
    have := h N (Nat.le_refl N) false 0 1 (by simp [mC]) (by simp [mC])
    exact absurd this (by decide)
  refine ⟨⟨false, true, by decide⟩, ?_, ?_, hC, ?_, fun _ _ _ h => h,
    fun hQ => hC (Q_imp_P mC hQ).2.2.2.1⟩
  · intro _ x y l hx hy
    cases x <;> cases y <;> simp [mC] at hx hy <;>
      first | rfl | (rcases hx with rfl | rfl <;> simp at hy)
  · intro _
    refine ⟨[0, 1, 2, 3], fun x l h => ?_⟩
    cases x <;> simp [mC] at h <;> rcases h with rfl | rfl <;> simp
  · intro _ x; exact ⟨if x then 2 else 0, Or.inl rfl⟩

/-- Not F: `true` is never registered. -/
abbrev mF : System where
  Ω := Bool
  Λ := Nat
  reg x l _ := x = false ∧ l = 0

theorem independence_F :
    CondO mF ∧ Always (RAt mF) ∧ Always (AAt mF) ∧ Always (CAt mF) ∧ ¬ Eventually (FAt mF) ∧
      ¬ Sometime (FAt mF) ∧ Always (SAt mF) ∧ ¬ Q mF := by
  have hF : ¬ Sometime (FAt mF) := by
    rintro ⟨N, h⟩
    obtain ⟨l, hl⟩ := h true
    simp [mF] at hl
  have hFe : ¬ Eventually (FAt mF) := fun ⟨N, h⟩ => hF ⟨N, h N (Nat.le_refl N)⟩
  exact ⟨⟨false, true, by decide⟩, fun _ x y l hx hy => by simp [mF] at hx hy; rw [hx.1, hy.1],
    fun _ => ⟨[0], fun _ l h => by simp [mF] at h; simp [h.2]⟩,
    fun _ _ _ _ hl hm => by simp [mF] at hl hm; rw [hl.2, hm.2], hFe, hF,
    fun _ _ _ h => h, fun hQ => hFe (Q_imp_P mF hQ).2.2.2.2.1⟩

/-- Not S: the two marks swap at every replay. -/
abbrev mS : System where
  Ω := Bool
  Λ := Bool
  reg x l t := l = (x != (t % 2 == 1))

theorem independence_S :
    CondO mS ∧ Always (RAt mS) ∧ Always (AAt mS) ∧ Always (CAt mS) ∧ Always (FAt mS) ∧
      ¬ Eventually (SAt mS) ∧ ¬ Q mS := by
  have hS : ¬ Eventually (SAt mS) := by
    rintro ⟨N, h⟩
    have h1 := h N (Nat.le_refl N) false _ rfl
    simp only [mS] at h1
    have : (N + 1) % 2 = 1 ↔ ¬ (N % 2 = 1) := by omega
    by_cases hN : N % 2 = 1 <;> simp_all
  refine ⟨⟨false, true, by decide⟩, ?_, fun _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩,
    ?_, fun t x => ⟨_, rfl⟩, hS, fun hQ => hS (Q_imp_P mS hQ).2.2.2.2.2⟩
  · intro t x y l hx hy
    simp only [mS] at hx hy
    rw [hx] at hy
    cases x <;> cases y <;> simp_all
  · intro t x l m hl hm
    simp only [mS] at hl hm
    rw [hl, hm]

/-! ## The conditions leave the ledger size free

The book's open premise P1 asks for a carrier with exactly five roles. Within this setting the
six conditions cannot supply that number: for every n ≥ 2 the identity registration on n
possibilities satisfies all six from birth and is a retained finite count. -/

abbrev canon (n : Nat) : System where
  Ω := Fin n
  Λ := Fin n
  reg x l _ := l = x

theorem PBirth_canon (n : Nat) (h : 2 ≤ n) : PBirth (canon n) := by
  refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun e => ?_⟩, ?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩
  · have := congrArg Fin.val e; simp at this
  · intro _ x y l (hx : l = x) (hy : l = y); exact hx.symm.trans hy
  · intro _; exact ⟨List.finRange n, fun _ l _ => List.mem_finRange l⟩
  · intro _ x l m (hl : l = x) (hm : m = x); exact hl.trans hm.symm
  · intro x; exact ⟨x, rfl⟩
  · intro _ _ _ h; exact h

theorem carrier_size_not_forced (n : Nat) (h : 2 ≤ n) :
    ∃ s : System, s.Ω = Fin n ∧ PBirth s ∧ P s ∧ Q s :=
  ⟨canon n, rfl, PBirth_canon n h, PBirth_imp_P _ (PBirth_canon n h),
    PBirth_imp_Q _ (PBirth_canon n h)⟩

end ToE.SixConditions
