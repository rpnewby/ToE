import ConditionLattice

/-!
# A periodic alternative to S admits lasting motion (G03, GCPU-02)

GCPU-02 asks for further alternatives to the six. The graded versions of C, R (#126, #127), A
(`BoundedMarks`) and O (`AtLeastPossibilities`) only change how many possibilities the six permit.
This module grades S. S says "what is registered stays registered at the next replay"; `SdAt d`
says "what is registered is registered again `d` replays later".

* `sd_one`: S with period 1 is S.
* `s_imp_sd`: S from some replay on gives S with every period `d ≥ 1`, from the same replay.
* `P_imp_PSd`: so every model of the six is a model of the six with S replaced by `SdAt d`.
* `periodic`: in a model of the altered six, from some replay on the registrations repeat exactly
  with period `d`: a possibility has mark `l` at `t + d` exactly when it has it at `t`.
* `cycle`: for `d ≥ 2`, a model with two possibilities whose marks cycle with period `d`.
* `cycle_PSd`, `cycle_not_S`, `cycle_not_P`: it satisfies the altered six but S fails at every
  replay, so it is not a model of the six.

Classification for G03: exact characterisation (period-`d` repetition) with a separating model.
The six admit no lasting motion (`native_motion_needs_not_S`); the periodic alternative to S
admits motion of every period `d ≥ 2`, so this is the first alternative in the catalogue that
changes the dynamics rather than the number of possibilities.
-/

namespace ToE.PeriodicStasis

open ToE.SixConditions ToE.ConditionLattice

/-- What is registered at `t` is registered again at `t + d`. -/
def SdAt (d : ℕ) (s : System) (t : ℕ) : Prop := ∀ x l, s.reg x l t → s.reg x l (t + d)

/-- The six with S replaced by `SdAt d`. -/
def PSd (d : ℕ) (s : System) : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧
    Eventually (FAt s) ∧ Eventually (SdAt d s)

/-- **Period 1 is S.** -/
theorem sd_one (s : System) (t : ℕ) : SdAt 1 s t ↔ SAt s t := Iff.rfl

/-- **S from some replay on gives every period.** -/
theorem s_imp_sd {s : System} {N : ℕ} (hS : ∀ t, N ≤ t → SAt s t) (d : ℕ) :
    ∀ t, N ≤ t → SdAt d s t := by
  intro t ht x l hr
  induction d with
  | zero => exact hr
  | succ d ih => exact hS (t + d) (by omega) x l ih

/-- **Every model of the six is a model of the periodic alternative.** -/
theorem P_imp_PSd {s : System} (hP : P s) (d : ℕ) : PSd d s := by
  obtain ⟨hO, hR, hA, hC, hF, ⟨N, hS⟩⟩ := hP
  exact ⟨hO, hR, hA, hC, hF, ⟨N, s_imp_sd hS d⟩⟩

/-- **The registrations repeat exactly with period `d`.** -/
theorem periodic {d : ℕ} {s : System} (h : PSd d s) :
    ∃ N, ∀ t, N ≤ t → ∀ x l, s.reg x l (t + d) ↔ s.reg x l t := by
  obtain ⟨-, -, -, ⟨N1, hC⟩, ⟨N2, hF⟩, ⟨N3, hS⟩⟩ := h
  refine ⟨N1 + N2 + N3, fun t ht x l => ⟨fun hr => ?_, fun hr => hS t (by omega) x l hr⟩⟩
  obtain ⟨m, hm⟩ := hF t (by omega) x
  have := hC (t + d) (by omega) x l m hr (hS t (by omega) x m hm)
  exact this ▸ hm

/-- The mark of possibility `b` at replay `t` in the cycle: `2 (t mod d) + b`. -/
def mark (d : ℕ) (b : Bool) (t : ℕ) : ℕ := 2 * (t % d) + (if b then 1 else 0)

/-- Two possibilities whose marks cycle with period `d`. -/
def cycle (d : ℕ) : System where
  Ω := Bool
  Λ := ℕ
  reg b l t := l = mark d b t

theorem cycle_reg {d : ℕ} {b : Bool} {l t : ℕ} : (cycle d).reg b l t ↔ l = mark d b t := Iff.rfl

theorem mark_inj {d : ℕ} {a b : Bool} {t : ℕ} (h : mark d a t = mark d b t) : a = b := by
  unfold mark at h
  cases a <;> cases b <;> simp at h ⊢

theorem mark_lt {d : ℕ} (hd : 1 ≤ d) (b : Bool) (t : ℕ) : mark d b t < 2 * d := by
  unfold mark
  have := Nat.mod_lt t (by omega : 0 < d)
  cases b <;> simp <;> omega

/-- **The cycle satisfies the six with S replaced by period `d`.** -/
theorem cycle_PSd {d : ℕ} (hd : 1 ≤ d) : PSd d (cycle d) := by
  refine ⟨⟨(true : Bool), (false : Bool), fun h => Bool.noConfusion h⟩, ⟨0, fun t _ x y l hx hy => ?_⟩,
    ⟨0, fun t _ => ⟨(List.range (2 * d) : List ℕ), fun x l hr => ?_⟩⟩,
    ⟨0, fun t _ x l m hl hm => ?_⟩, ⟨0, fun t _ x => ⟨mark d x t, cycle_reg.2 rfl⟩⟩,
    ⟨0, fun t _ x l hr => ?_⟩⟩
  · exact mark_inj ((cycle_reg.1 hx).symm.trans (cycle_reg.1 hy))
  · exact List.mem_range.2 ((cycle_reg.1 hr) ▸ mark_lt hd x t)
  · exact (cycle_reg.1 hl).trans (cycle_reg.1 hm).symm
  · refine cycle_reg.2 ((cycle_reg.1 hr).trans ?_)
    unfold mark
    rw [Nat.add_mod_right]

theorem mod_succ_ne {d : ℕ} (hd : 2 ≤ d) (t : ℕ) : t % d ≠ (t + 1) % d := by
  intro h'
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at h'
  have := Nat.mod_lt t (by omega : 0 < d)
  rcases Nat.lt_or_ge (t % d + 1) d with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · have e : t % d + 1 = d := by omega
    rw [e, Nat.mod_self] at h'
    omega

/-- **In the cycle S fails at every replay, for `d ≥ 2`.** -/
theorem cycle_not_S {d : ℕ} (hd : 2 ≤ d) (t : ℕ) : ¬ SAt (cycle d) t := by
  intro hS
  have h := cycle_reg.1 (hS false (mark d false t) (cycle_reg.2 rfl))
  unfold mark at h
  simp only [Bool.false_eq_true, ite_false, add_zero] at h
  exact mod_succ_ne hd t (by omega)

/-- **So the cycle is not a model of the six.** -/
theorem cycle_not_P {d : ℕ} (hd : 2 ≤ d) : ¬ P (cycle d) := by
  rintro ⟨-, -, -, -, -, ⟨N, hS⟩⟩
  exact cycle_not_S hd N (hS N le_rfl)

/-- **The periodic alternative is strictly weaker than the six for every `d ≥ 2`.** -/
theorem PSd_strict {d : ℕ} (hd : 2 ≤ d) : ∃ s, PSd d s ∧ ¬ P s :=
  ⟨cycle d, cycle_PSd (by omega), cycle_not_P hd⟩

end ToE.PeriodicStasis
