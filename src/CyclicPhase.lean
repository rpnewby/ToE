/-! Cyclic phase threshold (8 Dec 2026). A character k of Z_n, z -> exp(2 pi i k z / n), is real-valued
exactly when 2k = 0 mod n. A non-real character exists iff n >= 3 (take k = 1). -/
namespace GM.CanonLinkage

theorem nonreal_character_iff (n : Nat) : (∃ k, k < n ∧ (2 * k) % n ≠ 0) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨k, hk, h⟩
    rcases Nat.lt_or_ge n 3 with hn | hn
    · exfalso
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> omega
    · exact hn
  · intro hn
    exact ⟨1, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩

end GM.CanonLinkage
