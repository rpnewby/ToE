import ReplayObservables

/-!
# When the two readings of B4 agree (G04)

`ReplayObservables` compares two readings of B4, "observable = registration": the joint
observables (functions constant on joint equivalence) and the replay-generated ones (computed
from finitely many replay registrations). They agree on finite state spaces and separate on ℕ
with predecessor. This file says exactly when they agree, on any state space.

* `FinitelyDetermined F r`: finitely many replay words decide joint equivalence.
* `joint_replay_of_determined`, `determined_of_every`, `readings_agree_iff_determined`: every
  joint observable is replay-generated iff joint equivalence is finitely determined.
* `determined_of_finite`: a finite joint recipient is finitely determined.
* `finite_of_determined`: with finitely many readout values, a finitely determined joint
  recipient is finite.
* `readings_agree_iff_finite`: with finitely many readout values, the readings agree iff the
  joint recipient is finite.
* `pred_recipient_infinite`: in `ReplayObservables`' example the joint recipient is infinite,
  which is why the readings separate there.
* `noOps`, `identity_determined`, `identity_recipient_infinite`: with infinitely many readout
  values, the readings can agree on an infinite joint recipient (no operations, the identity
  readout), so finiteness of the values is needed in `readings_agree_iff_finite`.

Classification for G04: exact characterisation. For the chain, which works with finitely many
readout values, B4's two readings coincide exactly when the joint recipient is finite. On an
infinite recipient, choosing the joint reading over the operational one is a further premise.
-/

namespace ToE.ReplayFinite

open ToE.Composition ToE.JointObservables ToE.ReplayObservables

universe u v w

variable {ι : Type v} {X : Type u} {O : Type w} (F : ι → X → X) (r : X → O)

/-- Finitely many replay words decide joint equivalence. -/
def FinitelyDetermined : Prop :=
  ∃ ws : List (List ι), ∀ x y, record F r ws x = record F r ws y → jointEquiv F r x y

/-- **A finitely determined recipient makes every joint observable replay-generated.** -/
theorem joint_replay_of_determined [Nonempty X] (hd : FinitelyDetermined F r) {V : Type*}
    {G : X → V} (hG : JointFunction F r G) : ReplayGenerated F r G := by
  classical
  obtain ⟨ws, hws⟩ := hd
  refine ⟨ws, fun v => if hv : ∃ x, record F r ws x = v then G hv.choose
    else G (Classical.arbitrary X), fun x => ?_⟩
  have hx : ∃ y, record F r ws y = record F r ws x := ⟨x, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact hG _ _ (hws _ _ hx.choose_spec.symm)

/-- **If every joint observable is replay-generated, the recipient is finitely determined.**
The class map itself is a joint observable. -/
theorem determined_of_every
    (h : ∀ (V : Type u) (G : X → V), JointFunction F r G → ReplayGenerated F r G) :
    FinitelyDetermined F r := by
  obtain ⟨ws, g, hg⟩ := h _ (JointRecipient.mk F r)
    (fun x y hxy => (JointRecipient.mk_eq_iff F r x y).2 hxy)
  exact ⟨ws, fun x y hxy => (JointRecipient.mk_eq_iff F r x y).1 (by rw [hg x, hg y, hxy])⟩

/-- **The readings agree exactly when joint equivalence is finitely determined.** -/
theorem readings_agree_iff_determined [Nonempty X] :
    (∀ (V : Type u) (G : X → V), JointFunction F r G → ReplayGenerated F r G) ↔
      FinitelyDetermined F r :=
  ⟨determined_of_every F r, fun hd _ _ hG => joint_replay_of_determined F r hd hG⟩

/-- **A finite joint recipient is finitely determined.** -/
theorem determined_of_finite [Finite (JointRecipient F r)] : FinitelyDetermined F r := by
  classical
  have : Fintype (JointRecipient F r) := Fintype.ofFinite _
  have sep : ∀ p : JointRecipient F r × JointRecipient F r, ∃ w : List ι,
      p.1 ≠ p.2 → r (run F w p.1.out) ≠ r (run F w p.2.out) := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨[], fun hn => absurd h hn⟩
    · have hn : ¬ jointEquiv F r p.1.out p.2.out := fun hj =>
        h (by rw [← Quotient.out_eq p.1, ← Quotient.out_eq p.2]; exact Quotient.sound hj)
      obtain ⟨w, hw⟩ := not_forall.1 hn
      exact ⟨w, fun _ => hw⟩
  choose W hW using sep
  refine ⟨(Finset.univ : Finset _).toList.map W, fun x y hxy => by_contra fun hn => ?_⟩
  set a := JointRecipient.mk F r x
  set b := JointRecipient.mk F r y
  have hab : a ≠ b := fun he => hn ((JointRecipient.mk_eq_iff F r x y).1 he)
  have hmem : W (a, b) ∈ (Finset.univ : Finset _).toList.map W :=
    List.mem_map.2 ⟨(a, b), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  have hxy' := (record_eq_iff F r _ x y).1 hxy _ hmem
  have hxa : jointEquiv F r a.out x :=
    (JointRecipient.mk_eq_iff F r _ _).1 (Quotient.out_eq a)
  have hyb : jointEquiv F r b.out y :=
    (JointRecipient.mk_eq_iff F r _ _).1 (Quotient.out_eq b)
  exact hW (a, b) hab ((hxa _).trans (hxy'.trans (hyb _).symm))

/-- **With finitely many readout values, a finitely determined recipient is finite.** -/
theorem finite_of_determined [Finite O] (hd : FinitelyDetermined F r) :
    Finite (JointRecipient F r) := by
  obtain ⟨ws, hws⟩ := hd
  let f : JointRecipient F r → (Fin ws.length → O) :=
    Quotient.lift (fun x i => r (run F (ws.get i) x)) (fun x y hxy => funext fun i => hxy _)
  refine Finite.of_injective f fun a b hab => ?_
  induction a using Quotient.inductionOn with | h x => ?_
  induction b using Quotient.inductionOn with | h y => ?_
  apply Quotient.sound
  apply hws
  refine (record_eq_iff F r ws x y).2 fun w hw => ?_
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hw
  exact congrFun hab i

/-- **With finitely many readout values, the readings agree iff the joint recipient is
finite.** -/
theorem readings_agree_iff_finite [Finite O] [Nonempty X] :
    (∀ (V : Type u) (G : X → V), JointFunction F r G → ReplayGenerated F r G) ↔
      Finite (JointRecipient F r) :=
  ⟨fun h => finite_of_determined F r (determined_of_every F r h),
    fun _ _ _ hG => joint_replay_of_determined F r (determined_of_finite F r) hG⟩

/-- **The predecessor example has an infinite joint recipient.** -/
theorem pred_recipient_infinite : ¬ Finite (JointRecipient pred atZero) := fun hf =>
  id_not_replay ((readings_agree_iff_finite pred atZero).2 hf ℕ id id_joint)

/-- No operations. -/
def noOps : Empty → ℕ → ℕ := fun e => e.elim

/-- **With the identity readout, one replay (the empty word) decides joint equivalence.** -/
theorem identity_determined : FinitelyDetermined noOps (id : ℕ → ℕ) := by
  refine ⟨[[]], fun x y h w => ?_⟩
  have hxy : x = y := by
    simp only [record, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h
  rw [hxy]

/-- **Yet that joint recipient is infinite**, so finitely many readout values are needed in
`readings_agree_iff_finite`. -/
theorem identity_recipient_infinite : ¬ Finite (JointRecipient noOps (id : ℕ → ℕ)) := by
  intro hf
  have inj : Function.Injective (JointRecipient.mk noOps (id : ℕ → ℕ)) := fun x y h =>
    (JointRecipient.mk_eq_iff noOps id x y).1 h []
  have := Finite.of_injective _ inj
  exact not_finite ℕ

end ToE.ReplayFinite
