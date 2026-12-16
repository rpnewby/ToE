import Composition

/-!
# Layering and the emergence criterion (G11)

G02's criterion: combined operations are jointly sufficient for a readout when meet
equivalence (every operation alone leaves two states together) implies joint equivalence (no
combined word separates them); otherwise new distinctions emerge. Here one layer's states are
mapped to the next layer's states by a layer map `π : X → Y` that intertwines the operations,
`π (F i x) = G i (π x)`, and the upper layer has its own readout `s : Y → P`.

* `run_intertwine`, `iterate_intertwine`: words and iterates commute with the layer map.
* `joint_pullback`, `meet_pullback`: two lower states are equivalent for the composite readout
  `s ∘ π` exactly when their images are equivalent in the upper layer, for joint and for meet
  equivalence.
* `upper_sufficient_iff`: for a surjective layer map, the upper layer satisfies the criterion iff
  the lower layer does for the pulled-back readout `s ∘ π`. So layering transfers the criterion
  exactly along the pullback.
* `layering_creates`: the lower layer can satisfy the criterion while the upper layer fails it
  (the four-state system read in full, mapped identically to the same system read through `obs`).
* `layering_removes`: the lower layer can fail it while the upper layer satisfies it (the
  four-state system with `obs`, mapped to a one-point layer).

Classification for G11 (layering): exact characterisation and contingency. Layering neither
preserves nor reflects the criterion in general (both directions have countermodels); what
decides it at the upper layer is exactly the lower layer's behaviour under the pulled-back
readout. Emergence is therefore relative to the readout at each layer, not inherited.
-/

namespace ToE.Layering

open ToE.Composition ToE.FutureQuotient Function

variable {ι X Y P : Type*} (F : ι → X → X) (G : ι → Y → Y) (π : X → Y) (s : Y → P)

/-- The layer map intertwines the operations. -/
def Intertwines : Prop := ∀ i x, π (F i x) = G i (π x)

variable {F G π}

theorem run_intertwine (h : Intertwines F G π) (w : List ι) (x : X) :
    π (run F w x) = run G w (π x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp only [run_cons]; rw [ih, h]

theorem iterate_intertwine (h : Intertwines F G π) (i : ι) (n : ℕ) (x : X) :
    π ((F i)^[n] x) = (G i)^[n] (π x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, ih, h]

/-- **Joint equivalence pulls back.** -/
theorem joint_pullback (h : Intertwines F G π) (x y : X) :
    jointEquiv F (s ∘ π) x y ↔ jointEquiv G s (π x) (π y) := by
  refine forall_congr' fun w => ?_
  simp only [comp_apply, run_intertwine h]

/-- **Meet equivalence pulls back.** -/
theorem meet_pullback (h : Intertwines F G π) (x y : X) :
    meetEquiv F (s ∘ π) x y ↔ meetEquiv G s (π x) (π y) := by
  refine forall_congr' fun i => forall_congr' fun n => ?_
  simp only [comp_apply, iterate_intertwine h]

/-- **The upper layer's criterion is the lower layer's, for the pulled-back readout.** -/
theorem upper_sufficient_iff (h : Intertwines F G π) (hπ : Surjective π) :
    (∀ u v, meetEquiv G s u v → jointEquiv G s u v) ↔
      (∀ x y, meetEquiv F (s ∘ π) x y → jointEquiv F (s ∘ π) x y) := by
  constructor
  · intro hu x y hm
    exact (joint_pullback s h x y).2 (hu _ _ ((meet_pullback s h x y).1 hm))
  · intro hl u v hm
    obtain ⟨x, rfl⟩ := hπ u
    obtain ⟨y, rfl⟩ := hπ v
    exact (joint_pullback s h x y).1 (hl x y ((meet_pullback s h x y).2 hm))

/-- The full readout of the four-state system. -/
def full (x : Fin 4) : Fin 4 := x

/-- **Layering can create emergence.** The four-state system read in full satisfies the criterion;
the identity layer map to the same system read through `obs` fails it. -/
theorem layering_creates :
    (∀ x y, meetEquiv ops full x y → jointEquiv ops full x y) ∧
      Intertwines ops ops id ∧ ¬ (∀ u v, meetEquiv ops obs u v → jointEquiv ops obs u v) := by
  refine ⟨fun x y hm w => ?_, fun _ _ => rfl, fun h => combined_emergence.2 (h 0 2 combined_emergence.1)⟩
  have : x = y := hm false 0
  rw [this]

/-- **Layering can remove emergence.** The four-state system with `obs` fails the criterion; the
layer map to a one-point layer gives a layer that satisfies it. -/
theorem layering_removes :
    ¬ (∀ x y, meetEquiv ops obs x y → jointEquiv ops obs x y) ∧
      Intertwines ops (fun _ => id) (fun _ => ()) ∧
      (∀ u v : Unit, meetEquiv (fun (_ : Bool) => (id : Unit → Unit)) (fun _ => ()) u v →
        jointEquiv (fun (_ : Bool) => (id : Unit → Unit)) (fun _ => ()) u v) :=
  ⟨fun h => combined_emergence.2 (h 0 2 combined_emergence.1), fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

end ToE.Layering
