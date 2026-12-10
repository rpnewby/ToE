import SixConditions
import BurdenNotDetermined
import DeterminantOne
import AnomalyForcesFive

/-!
# Transport and burden; anomalies do not select a breaking; the six conditions compose

* `transport_iff_burden` (construction → transport bridge, genesis §5). With transport read as
  the kernel pair of a coarse-graining q = g ∘ κ and source burden as merged pairs, both are
  non-injectivity of q, and the theorem records that equivalence. It is definitional (blind
  review, 10 Dec 2026): it holds for any κ and does not show that the book's two gaps are one;
  that needs an argument that these definitions capture what the book means by each.
* `four_one_anomaly_free`: the 4 + 1 split is anomaly-free, as is every subgroup of an
  anomaly-free SU(5): anomaly freedom is inherited by subgroups, so anomalies can never select a
  breaking. (The SU(4) restriction 6 + 4 + 4̄ is vector-like, which the chirality premise
  N ≠ 4 already excludes.)
* `Q_prod`: the product of two retained finite counts is a retained finite count, and
  `ledger_length_mul` gives the product ledger list length as the product of the lengths. The six conditions therefore compose, but ledger multiplicativity holds in
  real, complex and quaternionic quantum theory alike (N(d) = d), so it does not by itself select
  complex amplitudes: local tomography concerns parameter counts, not ledger sizes.
-/

namespace ToE.SixConditions

theorem transport_iff_burden {n k m : Nat} (κ : Fin n → Fin k) (g : Fin k → Fin m) :
    (∃ x y, x ≠ y ∧ g (κ x) = g (κ y)) ↔ ¬ Eventually (RAt (byMap (g ∘ κ))) := by
  constructor
  · rintro ⟨x, y, hxy, he⟩ ⟨N, hR⟩
    exact hxy (hR N (Nat.le_refl N) x y (g (κ x)) rfl he)
  · intro h
    by_contra hc
    push_neg at hc
    exact h ⟨0, fun t _ x y l (hx : l = g (κ x)) (hy : l = g (κ y)) => by
      by_contra hne; exact hne (by have := hc x y hne; exact absurd (hx.symm.trans hy) this)⟩

/-- Product of two systems: possibilities and marks pair up. -/
def prod (a b : System) : System where
  Ω := a.Ω × b.Ω
  Λ := a.Λ × b.Λ
  reg x l t := a.reg x.1 l.1 t ∧ b.reg x.2 l.2 t

theorem Q_prod (a b : System) (ha : Q a) (hb : Q b) : Q (prod a b) := by
  obtain ⟨Na, κa, hga, hia, ⟨La, hLa⟩, ⟨xa, ya, hxa⟩⟩ := ha
  obtain ⟨Nb, κb, hgb, hib, ⟨Lb, hLb⟩, ⟨xb, _, _⟩⟩ := hb
  refine ⟨Na + Nb, fun x => (κa x.1, κb x.2), ?_, ?_, ⟨La ×ˢ Lb, ?_⟩,
    ⟨(xa, xb), (ya, xb), fun e => hxa (congrArg Prod.fst e)⟩⟩
  · intro t ht x l
    show (a.reg x.1 l.1 t ∧ b.reg x.2 l.2 t) ↔ l = (κa x.1, κb x.2)
    rw [hga t (by omega), hgb t (by omega)]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨rfl, rfl⟩
  · intro x y h
    have h1 := hia _ _ (congrArg Prod.fst h)
    have h2 := hib _ _ (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  · intro x; exact List.mem_product.2 ⟨hLa x.1, hLb x.2⟩

theorem ledger_length_mul {α β : Type} (La : List α) (Lb : List β) :
    (La ×ˢ Lb).length = La.length * Lb.length := List.length_product La Lb

end ToE.SixConditions

namespace ToE.DeterminantOne

theorem four_one_anomaly_free :
    cubicU1 1 1 1 1 (-4) = 0 ∧
    ∀ x : Fin 4 → ℚ, ∑ i, x i = 0 → ToE.AnomalyForcesFive.cubicAnomaly 4 1 x = 0 := by
  refine ⟨by rw [cubicU1_eq]; norm_num, fun x hx => ?_⟩
  rw [ToE.AnomalyForcesFive.anomaly_formula 4 1 x hx]; norm_num

end ToE.DeterminantOne
