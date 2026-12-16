import Mathlib

/-!
# Atomic neutrality from tracelessness (G09, charge)

The family is Λ²F ⊕ F* on F = ℂ⁵ with a split U(1) charge `y = (a, a, a, b, b)` (colour block,
support block), `b ≠ 0`, not assumed traceless. The weak isospin `T₃ = ±½` acts on the support
block. Electric charge is `Q = T₃ + c·y`; the unit is fixed by making the neutrino neutral,
`½ − c·b = 0`, so `c = 1/(2b)`. The states (`FamilyCharges.split_charges`) give:

* left up quark (in Λ²F, colour ⊗ support, `T₃ = +½`): `uL = ½ + (a + b)/(2b)`;
* left down quark (same, `T₃ = −½`): `dL = −½ + (a + b)/(2b)`;
* left electron (in F*, support, `T₃ = −½`, charge `−b`): `eL = −½ − b/(2b) = −1`;
* right up quark (conjugate of the colour–colour pair `2a`): `uR = −2a/(2b)`;
* right down quark (conjugate of the F* colour state `−a`): `dR = a/(2b)`;
* right electron (conjugate of the support–support pair `2b`): `eR = −2b/(2b) = −1`.

Results:

* `d_vector`, `e_vector`: the down quark and electron charges are the same left and right, for
  every `a, b`.
* `u_vector_iff`: the up quark charge is the same left and right iff `3a + 2b = 0`
  (tracelessness, determinant one).
* `hydrogen_charge`: the charge of a proton (u u d) with an electron is `(3a + 2b)/(2b)`.
* `hydrogen_neutral_iff`: hydrogen is neutral iff `3a + 2b = 0`.
* `charges_of_traceless`: then `uL = 2/3`, `dL = −1/3`, `eL = −1`, the proton has charge 1 and
  the neutron (u d d) is neutral.

`ElectricCharge` derives Q from the traceless Y = diag(−1/3, −1/3, −1/3, 1/2, 1/2) and the
family's charges from it. Here the trace is not assumed: it is what atomic neutrality forces.

Classification for G09 (charge): conditional derivation. Given the family content, the
neutral-neutrino unit and the proton and neutron as u u d and u d d, atomic neutrality is
equivalent to tracelessness of the charge on F, and the fractional quark charges follow. No
physical time, Hamiltonian or unit binding is used (C00 stays held). Cited, not formalised: the
quark content of the proton and neutron (colour binding); the assignment of `T₃` to the support
block. Not shown: why bound states form; their masses or sizes.
-/

namespace ToE.AtomicCharge

variable (a b : ℚ)

/-- Left up quark. -/
def uL : ℚ := 1 / 2 + (a + b) / (2 * b)
/-- Left down quark. -/
def dL : ℚ := -1 / 2 + (a + b) / (2 * b)
/-- Left electron. -/
def eL : ℚ := -1 / 2 - b / (2 * b)
/-- Right up quark. -/
def uR : ℚ := -(2 * a) / (2 * b)
/-- Right down quark. -/
def dR : ℚ := a / (2 * b)
/-- Right electron. -/
def eR : ℚ := -(2 * b) / (2 * b)

variable {a b}

/-- **The down quark charge is vector-like.** -/
theorem d_vector (hb : b ≠ 0) : dL a b = dR a b := by
  unfold dL dR; field_simp; ring

/-- **The electron charge is vector-like, and equal to −1.** -/
theorem e_vector (hb : b ≠ 0) : eL b = eR b ∧ eL b = -1 := by
  unfold eL eR; constructor <;> field_simp <;> ring

/-- **The up quark charge is vector-like iff the charge is traceless.** -/
theorem u_vector_iff (hb : b ≠ 0) : uL a b = uR a b ↔ 3 * a + 2 * b = 0 := by
  unfold uL uR
  rw [← sub_eq_zero]
  have : 1 / 2 + (a + b) / (2 * b) - -(2 * a) / (2 * b) = (3 * a + 2 * b) / (2 * b) := by
    field_simp; ring
  rw [this, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero hb)
  · exact Or.inl

/-- **Charge of hydrogen.** -/
theorem hydrogen_charge (hb : b ≠ 0) :
    2 * uL a b + dL a b + eL b = (3 * a + 2 * b) / (2 * b) := by
  unfold uL dL eL; field_simp; ring

/-- **Hydrogen is neutral iff the charge is traceless.** -/
theorem hydrogen_neutral_iff (hb : b ≠ 0) :
    2 * uL a b + dL a b + eL b = 0 ↔ 3 * a + 2 * b = 0 := by
  rw [hydrogen_charge hb, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero hb)
  · exact Or.inl

/-- **With tracelessness, the fractional charges follow.** -/
theorem charges_of_traceless (hb : b ≠ 0) (h : 3 * a + 2 * b = 0) :
    uL a b = 2 / 3 ∧ dL a b = -1 / 3 ∧ eL b = -1 ∧
      2 * uL a b + dL a b = 1 ∧ uL a b + 2 * dL a b = 0 := by
  have ha : a = -(2 * b) / 3 := by linarith
  subst ha
  unfold uL dL eL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end ToE.AtomicCharge
