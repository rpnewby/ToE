import SixConditions
import BurdenNotDetermined
import DeterminantOne
import AnomalyForcesFive

/-!
# Transport is burden; anomalies do not select 3 + 2; the six conditions compose

* `transport_iff_burden` (construction → transport bridge, genesis §5). Transport is read through
  the kernel pair of a coarse-graining q = g ∘ κ of an injective registration κ. The kernel pair
  is non-trivial (some x ≠ y with q x = q y) exactly when the coarse-grained registration
  `byMap q` fails separation R at every replay, i.e. exactly when it carries source burden
  (merged pairs). A coarse-graining that preserves separation gives only the trivial
  equivalence. So non-trivial transport and non-zero source burden are the same condition: the
  book's two open gaps (which coarse-graining; where burden comes from) are one gap.
* `four_one_anomaly_free`: the 4 + 1 split, U(1) direction (1, 1, 1, 1, −4), is free of the
  U(1)³ anomaly, and the SU(4)³ anomaly of Λ²F ⊕ F* also vanishes. So anomaly freedom does not
  select 3 + 2 over 4 + 1; `dim_forced` needs two non-abelian blocks, and that remains an input.
* `Q_prod`: the product of two retained finite counts is a retained finite count, with ledger
  size multiplicative. The six conditions therefore compose, but ledger multiplicativity holds in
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

end ToE.SixConditions

namespace ToE.DeterminantOne

theorem four_one_anomaly_free :
    cubicU1 1 1 1 1 (-4) = 0 ∧
    ∀ x : Fin 4 → ℚ, ∑ i, x i = 0 → ToE.AnomalyForcesFive.cubicAnomaly 4 1 x = 0 := by
  refine ⟨by rw [cubicU1_eq]; norm_num, fun x hx => ?_⟩
  rw [ToE.AnomalyForcesFive.anomaly_formula 4 1 x hx]; norm_num

end ToE.DeterminantOne
