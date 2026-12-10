import SixConditions

/-!
# The six conditions do not determine burden (genesis §4, the general burden law)

The book's proposed burden law takes the contribution of the six conditions to the burden of a
registration. `burden_not_function_of_conditions` shows that no such law can take only the six
truth values: two systems with the same truth value of every condition, at every replay, have
different source burden (number of pairs of possibilities merged by the eventual registration):
one pair against three. A burden law therefore needs graded inputs beyond the six conditions.
-/

namespace ToE.SixConditions

/-- Registration by a fixed map f, unchanging in replay. -/
abbrev byMap {n k : Nat} (f : Fin n → Fin k) : System where
  Ω := Fin n
  Λ := Fin k
  reg x l _ := l = f x

/-- Number of unordered merged pairs of f. -/
def merged {n k : Nat} (f : Fin n → Fin k) : Nat :=
  ((List.finRange n).flatMap fun i => (List.finRange n).filter fun j => i < j ∧ f i = f j).length

def f1 : Fin 3 → Fin 2 := fun i => if i.val = 2 then 1 else 0
def f3 : Fin 3 → Fin 2 := fun _ => 0

theorem profile_byMap {n k : Nat} (f : Fin n → Fin k) (hn : 2 ≤ n)
    (hR : ¬ ∀ x y, f x = f y → x = y) :
    CondO (byMap f) ∧ ¬ Eventually (RAt (byMap f)) ∧ Always (AAt (byMap f)) ∧
      Always (CAt (byMap f)) ∧ Always (FAt (byMap f)) ∧ Always (SAt (byMap f)) := by
  refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun e => by simpa using congrArg Fin.val e⟩, ?_,
    fun _ => ⟨List.finRange k, fun _ l _ => List.mem_finRange l⟩,
    fun _ x l m (hl : l = f x) (hm : m = f x) => hl.trans hm.symm,
    fun _ x => ⟨f x, rfl⟩, fun _ _ _ h => h⟩
  rintro ⟨N, h⟩
  exact hR fun x y hxy => h N (Nat.le_refl N) x y (f x) rfl hxy

theorem burden_not_function_of_conditions :
    (CondO (byMap f1) ↔ CondO (byMap f3)) ∧
    (Eventually (RAt (byMap f1)) ↔ Eventually (RAt (byMap f3))) ∧
    (Always (AAt (byMap f1)) ∧ Always (AAt (byMap f3))) ∧
    (Always (CAt (byMap f1)) ∧ Always (CAt (byMap f3))) ∧
    (Always (FAt (byMap f1)) ∧ Always (FAt (byMap f3))) ∧
    (Always (SAt (byMap f1)) ∧ Always (SAt (byMap f3))) ∧
    merged f1 = 1 ∧ merged f3 = 3 := by
  have h1 := profile_byMap f1 (by decide) (fun h => by have := h 0 1 (by decide); exact absurd this (by decide))
  have h3 := profile_byMap f3 (by decide) (fun h => by have := h 0 1 (by decide); exact absurd this (by decide))
  exact ⟨iff_of_true h1.1 h3.1, iff_of_false h1.2.1 h3.2.1, ⟨h1.2.2.1, h3.2.2.1⟩,
    ⟨h1.2.2.2.1, h3.2.2.2.1⟩, ⟨h1.2.2.2.2.1, h3.2.2.2.2.1⟩, ⟨h1.2.2.2.2.2, h3.2.2.2.2.2⟩,
    by decide +kernel, by decide +kernel⟩

end ToE.SixConditions
