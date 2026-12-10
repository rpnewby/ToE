/-! Embedding equivalence (8 Dec 2026). With block charges a = -2 on C^3 and b = 3 on C^2 (traceless: 3a + 2b = 0),
the charges of Lambda^2 F + F* are: Lambda^2 C^3: 2a; C^3 x C^2: a + b; Lambda^2 C^2: 2b; F*: -a, -b.
They coincide with the anomaly-fixed inventory (Ubar, Q, Ebar, Dbar, L) = (-4, 1, 6, 2, -3). The support block
C^2 itself carries charge b = 3, the charge of the Yukawa-forced scalar. -/
namespace GM.CanonLinkage

theorem embedding_charges :
    let a : Int := -2; let b : Int := 3
    3 * a + 2 * b = 0 ∧ 2 * a = -4 ∧ a + b = 1 ∧ 2 * b = 6 ∧ -a = 2 ∧ -b = -3 ∧ b = 3 := by
  decide

end GM.CanonLinkage
