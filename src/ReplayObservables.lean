import JointObservables

/-!
# B4 read operationally: observables from finitely many replays (G04)

G04's next check asks for an argument for or against B4, "observable = registration".
`JointObservables` shows that the observables, read as functions constant on joint equivalence,
are exactly the functions on the joint recipient. This file gives B4 an operational reading and
compares it with that one.

An observable is *replay-generated* when classical post-processing of the registrations after
finitely many replay words computes it: `G x = h (r (run w₁ x), …, r (run wₖ x))`.

* `replayGenerated_joint`: every replay-generated observable is a joint observable.
* `joint_replayGenerated`: on a finite nonempty state space every joint observable is
  replay-generated, and `replay_iff_joint` states the equivalence. This is an argument for B4:
  there, B4's observables are exactly what finitely many replay experiments can measure.
* `pred`, `atZero`, `id_joint`, `id_not_replay`: on infinite state spaces the two readings
  separate. Take predecessor on ℕ with a readout that sees 0. Then every state is its own joint
  class, so the identity is a joint observable, but no finite set of replays computes it.

Classification for G04: exact characterisation and impossibility result. On finite systems
the joint-recipient reading of B4 is the operational one, so B4 says nothing beyond "what replay
experiments can register". On infinite systems B4 is ambiguous between the two readings, and
the operational reading is strictly smaller. B4 itself stays an identification premise. No
native structure forces registration rather than some other base readout.
-/

namespace ToE.ReplayObservables

open ToE.Composition ToE.FutureQuotient ToE.JointObservables

variable {ι X O V : Type*} (F : ι → X → X) (r : X → O)

/-- The registrations after a list of replay words. -/
def record (ws : List (List ι)) (x : X) : List O := ws.map fun w => r (run F w x)

/-- An observable computed from finitely many replays by post-processing. -/
def ReplayGenerated (G : X → V) : Prop :=
  ∃ (ws : List (List ι)) (h : List O → V), ∀ x, G x = h (record F r ws x)

theorem record_eq_iff (ws : List (List ι)) (x y : X) :
    record F r ws x = record F r ws y ↔ ∀ w ∈ ws, r (run F w x) = r (run F w y) :=
  List.map_inj_left

/-- **Replay-generated observables are joint observables.** -/
theorem replayGenerated_joint {G : X → V} (hG : ReplayGenerated F r G) : JointFunction F r G := by
  obtain ⟨ws, h, hG⟩ := hG
  intro x y hxy
  rw [hG x, hG y, (record_eq_iff F r ws x y).2 fun w _ => hxy w]

/-- **On a finite state space, joint observables are replay-generated.** -/
theorem joint_replayGenerated [Finite X] [Nonempty X] {G : X → V} (hG : JointFunction F r G) :
    ReplayGenerated F r G := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have sep : ∀ p : X × X, ∃ w : List ι,
      ¬ jointEquiv F r p.1 p.2 → r (run F w p.1) ≠ r (run F w p.2) := by
    intro p
    by_cases h : jointEquiv F r p.1 p.2
    · exact ⟨[], fun hn => absurd h hn⟩
    · obtain ⟨w, hw⟩ := not_forall.1 h
      exact ⟨w, fun _ => hw⟩
  choose W hW using sep
  let ws : List (List ι) := (Finset.univ : Finset (X × X)).toList.map W
  refine ⟨ws, fun v => if hv : ∃ x, record F r ws x = v then G hv.choose
    else G (Classical.arbitrary X), fun x => ?_⟩
  have hx : ∃ y, record F r ws y = record F r ws x := ⟨x, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  refine hG _ _ (by_contra fun hn => hW (x, hx.choose) hn ?_)
  have hmem : W (x, hx.choose) ∈ ws :=
    List.mem_map.2 ⟨(x, hx.choose), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  exact ((record_eq_iff F r ws _ _).1 hx.choose_spec _ hmem).symm

/-- **On a finite state space the two readings of B4 agree.** -/
theorem replay_iff_joint [Finite X] [Nonempty X] (G : X → V) :
    ReplayGenerated F r G ↔ JointFunction F r G :=
  ⟨replayGenerated_joint F r, joint_replayGenerated F r⟩

/-- Predecessor on ℕ. -/
def pred : Unit → ℕ → ℕ := fun _ n => n - 1

/-- The readout sees only 0. -/
def atZero (n : ℕ) : Bool := decide (n = 0)

theorem run_pred (w : List Unit) (n : ℕ) : run pred w n = n - w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons _ w ih =>
    rw [run_cons, ih, List.length_cons]
    show n - 1 - w.length = n - (w.length + 1)
    omega

theorem le_of_joint {x y : ℕ} (h : jointEquiv pred atZero x y) : y ≤ x := by
  have := h (List.replicate x ())
  rw [run_pred, run_pred, List.length_replicate] at this
  have hx : atZero (x - x) = true := by simp [atZero]
  rw [hx] at this
  have := of_decide_eq_true this.symm
  omega

/-- **Every state of ℕ is its own joint class, so the identity is a joint observable.** -/
theorem id_joint : JointFunction pred atZero (id : ℕ → ℕ) := fun _ _ h =>
  le_antisymm (le_of_joint (jointEquiv_equivalence pred atZero |>.symm h)) (le_of_joint h)

/-- **No finite set of replays computes it.** -/
theorem id_not_replay : ¬ ReplayGenerated pred atZero (id : ℕ → ℕ) := by
  rintro ⟨ws, h, hG⟩
  set S := (ws.map List.length).sum
  have heq : record pred atZero ws (S + 1) = record pred atZero ws (S + 2) := by
    refine (record_eq_iff pred atZero ws _ _).2 fun w hw => ?_
    have hle : w.length ≤ S := List.le_sum_of_mem (List.mem_map_of_mem hw)
    rw [run_pred, run_pred]
    simp only [atZero]
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  have := (hG (S + 1)).trans ((congrArg h heq).trans (hG (S + 2)).symm)
  simp at this

/-- **The readings separate on infinite state spaces.** -/
theorem readings_separate :
    JointFunction pred atZero (id : ℕ → ℕ) ∧ ¬ ReplayGenerated pred atZero (id : ℕ → ℕ) :=
  ⟨id_joint, id_not_replay⟩

end ToE.ReplayObservables
