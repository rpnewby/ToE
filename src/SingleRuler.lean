import Bridge

/-!
# One ruler (RTP_SINGLE_RULER)

Owner statement (10 Dec 2026): there is exactly one ruler ℓ₀; the Canon does not fix it and it had not
been derived. Under the bridge, a coupling of mass dimension d is registered at replay t by its value in
units of the scale, g·2^(−d t) (`couplingReg`), and persistence S holds exactly when d = 0
(`persistence_iff_marginal`).

* `single_ruler`: a family of nonzero couplings all persist across replays exactly when every one of
  them is dimensionless. So no persistent coupling carries a scale of its own; the only dimensionful
  quantity left is the replay step itself, which is ℓ₀.
* `no_fundamental_mass`: a nonzero mass-squared parameter (dimension 2) does not persist. A fundamental
  mass scale is excluded; every mass must be produced from ℓ₀ by the dynamics.

Consequence: the Single Ruler law follows from the bridge clause on S. It also fixes what the Higgs
sector must do (REC_G01): its scale has to come out of ℓ₀ with no fitted dimensionful parameter.
Stays a reading: the bridge's registration of a coupling by its value in scale units.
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
