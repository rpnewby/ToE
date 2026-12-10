/-! Block split forced by the cubic anomaly (8 Dec 2026). For Lambda^2 F + F* on C^p + C^s with p >= 3,
the SU(p)^3 anomaly is (p - 4) + s - 1 (Lambda^2 of the p-block, the bifundamental counted s times,
the antifundamental); it vanishes only when p + s = 5, which with s >= 2 leaves p = 3, s = 2. -/
namespace GM.CanonLinkage

theorem split_forced (p s : Int) (hp : 3 ≤ p) (hs : 2 ≤ s)
    (hA : (p - 4) + s - 1 = 0) : p = 3 ∧ s = 2 := by
  omega

end GM.CanonLinkage
