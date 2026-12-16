import RobustCommute

/-!
# Robustness depends on the presentation of the dynamics (G11)

`RobustBool` and `RobustCommute` decide robustness (no emergence for any readout) and show that
commutation does not characterise it. This file asks whether robustness is a property of the
dynamics itself, the transformations the operations generate, or of the chosen generating
operations. It is the latter.

* `run_append`: a concatenated word runs its parts in order.
* `saturate F`: the family whose operations are all words of `F`; `saturate_single` shows it
  contains every operation of `F`, and `run_saturate` that its words are words of `F`, so it
  generates exactly the same transformations.
* `saturate_robust`: the saturation of every family is robust. A single step of each word
  already reads every combined experiment.
* `run_extend`, `robust_extend`: adding one derived operation, a word of the family, keeps a
  robust family robust. Derived operations can remove emergence but never create it.
* `robustness_depends_on_presentation`: the torus translations are not robust, while their
  saturation, which generates the same transformations, is.

Classification for G11: impossibility result, with an exact closure property. No criterion
stated only in terms of the generated transformations (the monoid of the dynamics) can decide
robustness. Emergence in the sense of `LayerRobustness` measures the gap between the chosen
elementary operations and their combinations.
-/

namespace ToE.RobustSaturation

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness ToE.ObservableAlgebra
  ToE.RobustCommute Function

universe u

variable {ι X : Type*}

/-- **A concatenated word runs its parts in order.** -/
theorem run_append (F : ι → X → X) (a b : List ι) (x : X) :
    run F (a ++ b) x = run F b (run F a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih => exact ih (F i x)

/-- The saturation of `F`: every word of `F` is an operation. -/
def saturate (F : ι → X → X) : List ι → X → X := fun w => run F w

/-- **The saturation contains every operation of `F`.** -/
theorem saturate_single (F : ι → X → X) (i : ι) : saturate F [i] = F i :=
  funext fun _ => rfl

/-- **Words of the saturation are words of `F`.** -/
theorem run_saturate (F : ι → X → X) (v : List (List ι)) (x : X) :
    run (saturate F) v x = run F v.flatten x := by
  induction v generalizing x with
  | nil => rfl
  | cons w v ih =>
    rw [run_cons, ih, List.flatten_cons, run_append]
    rfl

/-- **Every saturation is robust.** -/
theorem saturate_robust (F : ι → X → X) : Robust.{u} (saturate F) := by
  intro P r x y hm v
  rw [run_saturate, run_saturate]
  simpa only [iterate_one, saturate] using hm v.flatten 1

/-- `F` with one more operation `g`, indexed by `none`. -/
def extend (F : ι → X → X) (g : X → X) : Option ι → X → X
  | none => g
  | some i => F i

/-- Replace each use of the added operation by the word `w₀`. -/
def expand (w₀ : List ι) : List (Option ι) → List ι
  | [] => []
  | none :: v => w₀ ++ expand w₀ v
  | some i :: v => i :: expand w₀ v

/-- **Words with a derived operation are words of `F`.** -/
theorem run_extend (F : ι → X → X) (w₀ : List ι) (v : List (Option ι)) (x : X) :
    run (extend F (run F w₀)) v x = run F (expand w₀ v) x := by
  induction v generalizing x with
  | nil => rfl
  | cons o v ih =>
    cases o with
    | none =>
      rw [run_cons, ih]
      show run F (expand w₀ v) (run F w₀ x) = run F (w₀ ++ expand w₀ v) x
      rw [run_append]
    | some i =>
      rw [run_cons, ih]
      rfl

/-- **Adding a derived operation keeps a robust family robust.** -/
theorem robust_extend {F : ι → X → X} (hF : Robust.{u} F) (w₀ : List ι) :
    Robust.{u} (extend F (run F w₀)) := by
  intro P r x y hm v
  rw [run_extend, run_extend]
  exact hF P r x y (fun i => hm (some i)) _

/-- **Robustness depends on the presentation.** The torus translations are not robust; their
saturation contains them, generates the same transformations, and is robust. -/
theorem robustness_depends_on_presentation :
    ¬ Robust.{0} shifts ∧ Robust.{0} (saturate shifts) ∧
      (∀ i, saturate shifts [i] = shifts i) ∧
      (∀ v x, run (saturate shifts) v x = run shifts v.flatten x) :=
  ⟨shifts_not_robust, saturate_robust _, saturate_single _, run_saturate _⟩

end ToE.RobustSaturation
