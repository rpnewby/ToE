import ConditionSubsets

/-!
# Physically distinct universes versus non-isomorphic models (G03)

`ConditionSubsets` shows the 64 subsets of the six conditions generate 64 distinct model
classes. G03 asks to distinguish models from physically distinct universes. A mark that is never
registered leaves no record: no replay registers it, so no readout can see it. Here two systems
are *physically equivalent* when they are isomorphic after removing the marks that are never
registered (`trim`).

* `holds_iso`, `holds_trim`: each of the six conditions is invariant under isomorphism and under
  trimming, so `holds_physEquiv`: physically equivalent systems satisfy the same conditions, and
  the 64 classes are unions of physical classes.
* `physEquiv_of_iso`: isomorphic systems are physically equivalent.
* `holds_addMark`, `physEquiv_addMark`: adding a never-registered mark changes no condition and
  keeps physical equivalence.
* `not_iso_addMark`: if every mark of `s` is registered somewhere, `s` and `s` with an added
  mark are not isomorphic.
* `every_class_splits`: in each of the 64 classes there are two systems that are physically
  equivalent and not isomorphic.

Classification for G03: impossibility result and exact descent. Model non-isomorphism strictly
refines physical distinctness in every class, so counting models overcounts universes; the
condition classes themselves are physical (they descend to physical classes). The definition
used here (isomorphism after trimming unregistered marks) is one candidate; the programme's
alternative, non-isomorphism of joint recipients, is coarser still and is not treated here.
-/

namespace ToE.PhysicalDistinctness

open ToE.SixConditions ToE.ConditionSubsets

/-- An isomorphism of systems: bijections of possibilities and marks preserving registration. -/
structure ModelIso (s s' : System) where
  eΩ : s.Ω ≃ s'.Ω
  eΛ : s.Λ ≃ s'.Λ
  reg : ∀ x l t, s.reg x l t ↔ s'.reg (eΩ x) (eΛ l) t

/-- A mark is used if some possibility registers it at some replay. -/
def Used (s : System) (l : s.Λ) : Prop := ∃ x t, s.reg x l t

/-- Remove the marks that are never registered. -/
def trim (s : System) : System := ⟨s.Ω, {l // Used s l}, fun x l t => s.reg x l.1 t⟩

/-- Physical equivalence: isomorphic after trimming. -/
def PhysEquiv (s s' : System) : Prop := Nonempty (ModelIso (trim s) (trim s'))

/-- Add one mark that is never registered. -/
def addMark (s : System) : System :=
  ⟨s.Ω, Option s.Λ, fun x l t => match l with | none => False | some l => s.reg x l t⟩

section Invariance

variable {s s' : System}

theorem holds_iso (e : ModelIso s s') (X : Cond) : Holds X s ↔ Holds X s' := by
  cases X
  · exact ⟨fun ⟨a, b, h⟩ => ⟨e.eΩ a, e.eΩ b, fun h' => h (e.eΩ.injective h')⟩,
      fun ⟨a, b, h⟩ => ⟨e.eΩ.symm a, e.eΩ.symm b, fun h' => h (e.eΩ.symm.injective h')⟩⟩
  · refine ev_congr fun t => ⟨fun h x y l hx hy => ?_, fun h x y l hx hy => ?_⟩
    · have := h (e.eΩ.symm x) (e.eΩ.symm y) (e.eΛ.symm l) ((e.reg _ _ _).2 (by simpa using hx))
        ((e.reg _ _ _).2 (by simpa using hy))
      simpa using congrArg e.eΩ this
    · exact e.eΩ.injective (h _ _ _ ((e.reg _ _ _).1 hx) ((e.reg _ _ _).1 hy))
  · refine ev_congr fun t => ⟨fun ⟨L, hL⟩ => ⟨L.map e.eΛ, fun x l hx => ?_⟩,
      fun ⟨L, hL⟩ => ⟨L.map e.eΛ.symm, fun x l hx => ?_⟩⟩
    · have := hL (e.eΩ.symm x) (e.eΛ.symm l) ((e.reg _ _ _).2 (by simpa using hx))
      exact List.mem_map.2 ⟨_, this, by simp⟩
    · have := hL (e.eΩ x) (e.eΛ l) ((e.reg _ _ _).1 hx)
      exact List.mem_map.2 ⟨_, this, by simp⟩
  · refine ev_congr fun t => ⟨fun h x l m hl hm => ?_, fun h x l m hl hm => ?_⟩
    · have := h (e.eΩ.symm x) (e.eΛ.symm l) (e.eΛ.symm m) ((e.reg _ _ _).2 (by simpa using hl))
        ((e.reg _ _ _).2 (by simpa using hm))
      simpa using congrArg e.eΛ this
    · exact e.eΛ.injective (h _ _ _ ((e.reg _ _ _).1 hl) ((e.reg _ _ _).1 hm))
  · refine ev_congr fun t => ⟨fun h x => ?_, fun h x => ?_⟩
    · obtain ⟨l, hl⟩ := h (e.eΩ.symm x)
      exact ⟨e.eΛ l, by simpa using (e.reg _ _ _).1 hl⟩
    · obtain ⟨l, hl⟩ := h (e.eΩ x)
      exact ⟨e.eΛ.symm l, (e.reg _ _ _).2 (by simpa using hl)⟩
  · refine ev_congr fun t => ⟨fun h x l hx => ?_, fun h x l hx => ?_⟩
    · have := h (e.eΩ.symm x) (e.eΛ.symm l) ((e.reg _ _ _).2 (by simpa using hx))
      simpa using (e.reg _ _ _).1 this
    · exact (e.reg _ _ _).2 (h _ _ ((e.reg _ _ _).1 hx))

theorem holds_trim (X : Cond) : Holds X (trim s) ↔ Holds X s := by
  classical
  cases X
  · exact Iff.rfl
  · refine ev_congr fun t => ⟨fun h x y l hx hy => h x y ⟨l, x, t, hx⟩ hx hy,
      fun h x y l hx hy => h x y l.1 hx hy⟩
  · refine ev_congr fun t => ⟨fun ⟨L, hL⟩ => ⟨L.map Subtype.val, fun x l hx =>
      List.mem_map.2 ⟨⟨l, x, t, hx⟩, hL x ⟨l, x, t, hx⟩ hx, rfl⟩⟩,
      fun ⟨L, hL⟩ => ⟨L.filterMap (fun l => if h : Used s l then some ⟨l, h⟩ else none),
        fun x l hx => List.mem_filterMap.2 ⟨l.1, hL x l.1 hx, by split <;> first | rfl | exact absurd l.2 ‹_›⟩⟩⟩
  · refine ev_congr fun t => ⟨fun h x l m hl hm => ?_, fun h x l m hl hm => Subtype.ext (h x _ _ hl hm)⟩
    have := h x ⟨l, x, t, hl⟩ ⟨m, x, t, hm⟩ hl hm
    exact congrArg Subtype.val this
  · refine ev_congr fun t => ⟨fun h x => ?_, fun h x => ?_⟩
    · obtain ⟨l, hl⟩ := h x; exact ⟨l.1, hl⟩
    · obtain ⟨l, hl⟩ := h x; exact ⟨⟨l, x, t, hl⟩, hl⟩
  · exact ev_congr fun t => ⟨fun h x l hx => h x ⟨l, x, t, hx⟩ hx, fun h x l hx => h x l.1 hx⟩

/-- **Physically equivalent systems satisfy the same conditions.** -/
theorem holds_physEquiv (h : PhysEquiv s s') (X : Cond) : Holds X s ↔ Holds X s' := by
  obtain ⟨e⟩ := h
  rw [← holds_trim, holds_iso e, holds_trim]

/-- **Isomorphic systems are physically equivalent.** -/
theorem physEquiv_of_iso (e : ModelIso s s') : PhysEquiv s s' := by
  have hu : ∀ l, Used s l ↔ Used s' (e.eΛ l) := fun l =>
    ⟨fun ⟨x, t, h⟩ => ⟨e.eΩ x, t, (e.reg _ _ _).1 h⟩,
      fun ⟨x, t, h⟩ => ⟨e.eΩ.symm x, t, (e.reg _ _ _).2 (by simpa using h)⟩⟩
  exact ⟨⟨e.eΩ, e.eΛ.subtypeEquiv hu, fun x l t => e.reg x l.1 t⟩⟩

end Invariance

section AddMark

variable (s : System)

theorem holds_addMark (X : Cond) : Holds X (addMark s) ↔ Holds X s := by
  cases X
  · exact Iff.rfl
  · refine ev_congr fun t => ⟨fun h x y l hx hy => h x y (some l) hx hy, fun h x y l hx hy => ?_⟩
    cases l with
    | none => exact hx.elim
    | some l => exact h x y l hx hy
  · refine ev_congr fun t => ⟨fun ⟨L, hL⟩ => ⟨L.filterMap id, fun x l hx =>
      List.mem_filterMap.2 ⟨some l, hL x (some l) hx, rfl⟩⟩,
      fun ⟨L, hL⟩ => ⟨L.map some, fun x l hx => ?_⟩⟩
    cases l with
    | none => exact hx.elim
    | some l => exact List.mem_map.2 ⟨l, hL x l hx, rfl⟩
  · refine ev_congr fun t => ⟨fun h x l m hl hm => Option.some_injective _ (h x (some l) (some m) hl hm),
      fun h x l m hl hm => ?_⟩
    cases l with
    | none => exact hl.elim
    | some l =>
      cases m with
      | none => exact hm.elim
      | some m => exact congrArg some (h x l m hl hm)
  · refine ev_congr fun t => ⟨fun h x => ?_, fun h x => ?_⟩
    · obtain ⟨l, hl⟩ := h x
      cases l with
      | none => exact hl.elim
      | some l => exact ⟨l, hl⟩
    · obtain ⟨l, hl⟩ := h x; exact ⟨some l, hl⟩
  · refine ev_congr fun t => ⟨fun h x l hx => h x (some l) hx, fun h x l hx => ?_⟩
    cases l with
    | none => exact hx.elim
    | some l => exact h x l hx

/-- The used marks of `s` and of `addMark s` correspond. -/
def usedEquiv : {l // Used s l} ≃ {l // Used (addMark s) l} where
  toFun l := ⟨some l.1, l.2⟩
  invFun l := match l with
    | ⟨none, h⟩ => False.elim (by obtain ⟨_, _, h⟩ := h; exact h)
    | ⟨some l, h⟩ => ⟨l, h⟩
  left_inv l := rfl
  right_inv l := by
    obtain ⟨l, hl⟩ := l
    cases l with
    | none => obtain ⟨_, _, h⟩ := hl; exact h.elim
    | some l => rfl

theorem physEquiv_addMark : PhysEquiv s (addMark s) :=
  ⟨⟨Equiv.refl _, usedEquiv s, fun _ _ _ => Iff.rfl⟩⟩

/-- **With every mark registered, adding a mark breaks isomorphism.** -/
theorem not_iso_addMark (hall : ∀ l, Used s l) : ¬ Nonempty (ModelIso s (addMark s)) := by
  rintro ⟨e⟩
  obtain ⟨x, t, h⟩ := hall (e.eΛ.symm none)
  have key : e.eΛ (e.eΛ.symm none) = none := e.eΛ.apply_symm_apply none
  have h2 := (e.reg x (e.eΛ.symm none) t).1 h
  rw [key] at h2
  exact h2

end AddMark

theorem canon_used (n : ℕ) (l : (canon n).Λ) : Used (canon n) l := ⟨l, 0, rfl⟩

/-- **Every one of the 64 classes contains two physically equivalent, non-isomorphic systems.** -/
theorem every_class_splits (T : Finset Cond) :
    ∃ s s' : System, s ∈ classOf T ∧ s' ∈ classOf T ∧ PhysEquiv s s' ∧
      ¬ Nonempty (ModelIso s s') := by
  have hP : P (canon 2) := PBirth_imp_P _ (PBirth_canon 2 le_rfl)
  have hs : canon 2 ∈ classOf T := mem_of_P hP T
  refine ⟨canon 2, addMark (canon 2), hs, fun X hX => (holds_addMark _ X).2 (hs X hX),
    physEquiv_addMark _, not_iso_addMark _ (canon_used 2)⟩

end ToE.PhysicalDistinctness
