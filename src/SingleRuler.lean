import Bridge

/-!
# Toward one ruler (RTP_SINGLE_RULER, conditional)

Owner statement (10 Dec 2026): there is exactly one ruler ℓ₀; the Canon does not fix it and it had not
been derived. Under the bridge, a coupling of mass dimension d is registered at replay t by its value in
units of the scale, g·2^(−d t) (`couplingReg`), and persistence S holds exactly when d = 0
(`persistence_iff_marginal`).

* `single_ruler`: a given family of nonzero couplings all persist across replays exactly when every
  one of them is dimensionless.
* `no_fundamental_mass`: a nonzero mass-squared parameter (dimension 2), registered this way, does not
  persist.

What this does and does not show. Conditionally on two premises that are not proved here, it gives the
Single Ruler law: (1) exhaustiveness, every dimensionful parameter of the theory is registered as a
coupling in this way; (2) the replay step is a dimensionful scale, ℓ₀. Under (1) no persistent
parameter carries a scale, so under (2) the replay step is the only one. Neither premise is proved,
so RTP_SINGLE_RULER stays open; this file supplies the step from those premises to the law.
-/

namespace ToE.Bridge

open ToE.SixConditions

theorem single_ruler {ι : Type} (g : ι → ℚ) (hg : ∀ i, g i ≠ 0) (d : ι → ℤ) :
    (∀ i, Always (SAt (couplingReg (g i) (d i)))) ↔ ∀ i, d i = 0 :=
  ⟨fun h i => (persistence_iff_marginal (g i) (hg i) (d i)).1 (h i),
   fun h i => (persistence_iff_marginal (g i) (hg i) (d i)).2 (h i)⟩

theorem no_fundamental_mass (m2 : ℚ) (hm : m2 ≠ 0) : ¬ Always (SAt (couplingReg m2 2)) :=
  fun h => absurd ((persistence_iff_marginal m2 hm 2).1 h) (by decide)

end ToE.Bridge
