# Statements
The literal Lean declarations, proofs omitted, each followed by what it says in plain words. The Lean is authoritative; the plain words are an interpretation.

## `src/UpperChainRankLaw.lean`

```lean
def fibrePairEquiv (q : V →+ W) : {p : V × V // q p.1 = q p.2} ≃ V × {k : V // q k = 0}
```

The ordered pairs merged by q correspond one-to-one with a base point and an element of the kernel.

```lean
theorem card_fibrePairs [Fintype V] [DecidableEq W] (q : V →+ W) :
    Fintype.card {p : V × V // q p.1 = q p.2} =
      Fintype.card V * Fintype.card {k : V // q k = 0}
```

For an additive homomorphism q between commutative groups, with V finite, the number of ordered pairs with q x = q y is |V| × |ker q|. It counts equivalent pairs; the link to the burden counts is stated in the file's comment.

## `src/CanonLinkage.lean`

```lean
theorem det_compat (a b : ℤ) (h : 3 * a + 2 * b = 0) : ∃ c : ℤ, a = -2 * c ∧ b = 3 * c
```

Integers with 3a + 2b = 0 are (−2c, 3c) for some integer c.

```lean
theorem det_compat_primitive (a b : ℤ) (h : 3 * a + 2 * b = 0)
    (hp : ∀ d : ℤ, d ∣ a → d ∣ b → d = 1 ∨ d = -1) :
    (a = -2 ∧ b = 3) ∨ (a = 2 ∧ b = -3)
```

If a and b have no common divisor other than ±1, the solution is (−2, 3) or (2, −3).

```lean
theorem family_anomaly_free :
    (2 - 1 - 1 : ℤ) = 0 ∧                                  -- SU(3)^3 (triplet index signs x weak dim)
    (2 * 1 + (-4) + 2 : ℤ) = 0 ∧                           -- SU(3)^2 U(1)
    (3 * 1 + (-3) : ℤ) = 0 ∧                               -- SU(2)^2 U(1)
    (6 * 1 + 3 * (-4) + 3 * 2 + 2 * (-3) + 6 : ℤ) = 0 ∧    -- gravitational
    (6 * 1 ^ 3 + 3 * (-4) ^ 3 + 3 * 2 ^ 3 + 2 * (-3) ^ 3 + 6 ^ 3 : ℤ) = 0 ∧  -- U(1)^3
    (3 + 1 : ℕ) % 2 = 0
```

Six numerical identities hold for (1, −4, 2, −3, 6). The comments identify them with the SU(3)³, SU(3)²U(1), SU(2)²U(1), gravitational, U(1)³ and Witten anomaly conditions; that identification is standard physics, not formalised here.

```lean
theorem inventory_unique (u d l e : ℤ)
    (h1 : 2 + u + d = 0) (h2 : 3 + l = 0) (h3 : 6 + 3 * u + 3 * d + 2 * l + e = 0)
    (h4 : 6 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0) :
    (u = -4 ∧ d = 2 ∧ l = -3 ∧ e = 6) ∨ (u = 2 ∧ d = -4 ∧ l = -3 ∧ e = 6)
```

Integers satisfying the four stated anomaly equations with Q = 1 are (−4, 2, −3, 6) or (2, −4, −3, 6). The multiplet content is an input.

```lean
theorem index_ratios :
    (3 * (-2) ^ 2 + 2 * 3 ^ 2 : ℤ) = 30 ∧
    (6 * 1 ^ 2 + 3 * (-4) ^ 2 + 3 * 2 ^ 2 + 2 * (-3) ^ 2 + 6 ^ 2 : ℤ) = 120 ∧
    (120 : ℤ) * 1 = 60 * 2 ∧
    (3 * 120 : ℤ) = 5 * (36 * 2)
```

Four integer identities about index sums on the carrier and on one family.

## `src/ExchangeSign.lean`

```lean
theorem exchange_sign {G : Type*} [Group G] (X Y c : G)
    (hX : X * X = 1) (hc : ∀ g : G, c * g = g * c)
    (h : X * Y = c * (Y * X)) : c * c = 1
```

In any group, if X² = 1, c is central and XY = c·YX, then c² = 1.

## `src/CPPhases.lean`

```lean
theorem cp_phase_threshold :
    (1 - 1) * (1 - 2) / 2 = 0 ∧ (2 - 1) * (2 - 2) / 2 = 0 ∧ (3 - 1) * (3 - 2) / 2 = 1
```

In natural-number arithmetic, (N−1)(N−2)/2 is 0, 0 and 1 at N = 1, 2, 3. That this formula counts physical CP phases is Kobayashi and Maskawa's 1973 result, cited in the comment.

```lean
theorem cp_phase_pos (N : ℕ) (h : 3 ≤ N) : 1 ≤ (N - 1) * (N - 2) / 2
```

For N ≥ 3, (N−1)(N−2)/2 ≥ 1.

## `src/CyclicPhase.lean`

```lean
theorem nonreal_character_iff (n : Nat) : (∃ k, k < n ∧ (2 * k) % n ≠ 0) ↔ 3 ≤ n
```

There is a k < n with 2k not divisible by n exactly when n ≥ 3. The comment explains why this is the condition for a non-real character of a cyclic group of order n.

## `src/SplitForcing.lean`

```lean
theorem split_forced (p s : Int) (hp : 3 ≤ p) (hs : 2 ≤ s)
    (hA : (p - 4) + s - 1 = 0) : p = 3 ∧ s = 2
```

Integers p ≥ 3 and s ≥ 2 with (p − 4) + s − 1 = 0 are p = 3, s = 2. The comment derives the expression as the SU(p)³ anomaly of Λ²F + F*.

## `src/EmbeddingEquivalence.lean`

```lean
theorem embedding_charges :
    let a : Int
```

With a = −2 and b = 3, the traceless-embedding charges are −4, 1, 6, 2, −3, which match the anomaly-fixed inventory.

## `src/SixConditions.lean`

The setting: a `System` has a type `Ω` of possibilities, a type `Λ` of marks and a relation `reg x l t`, read "at replay t, possibility x carries mark l". The conditions at a replay are `RAt` (no two possibilities share a mark), `AAt` (some list contains every mark in use), `CAt` (no possibility carries two marks), `FAt` (every possibility carries a mark) and `SAt` (a mark carried at t is carried at t + 1); `CondO` says there are two different possibilities. `P` requires `CondO` and the other five from some replay on. `PBirth` requires them at every replay (F at some replay). `PAmended` requires R, A, C, S from some replay on and F at some replay.

```lean
def Q : Prop :=
  ∃ (N : Nat) (κ : s.Ω → s.Λ),
    (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧
    (∃ L : List s.Λ, ∀ x, κ x ∈ L) ∧
    (∃ x y, κ x ≠ κ y)
```

From some replay on, the registration is one fixed injective map onto a finite list of marks, taking at least two values.

```lean
theorem P_iff_Q (s : System) : P s ↔ Q s
```

The six conditions, each from some replay on, hold exactly when the registration is a retained finite count. Q matches the conditions clause by clause, so this is a characterisation lemma.

```lean
theorem independence_S :
    CondO mS ∧ Always (RAt mS) ∧ Always (AAt mS) ∧ Always (CAt mS) ∧ Always (FAt mS) ∧
      ¬ Eventually (SAt mS) ∧ ¬ Q mS
```

One of six theorems of the same shape (`independence_O`, `_R`, `_A`, `_C`, `_F`, `_S`): a named system in which the other five hold at every replay, the named condition fails at every replay from some point on, and Q fails.

```lean
theorem PBirth_imp_Q (s : System) : PBirth s → Q s
theorem Q_not_imp_PBirth : ¬ (∀ s : System, Q s → PBirth s)
theorem PAmended_not_imp_Q : ¬ (∀ s : System, PAmended s → Q s)
```

The from-birth reading is sufficient but not necessary. The reading in which F is only required at some replay is not sufficient: a system can register everything once and nothing afterwards.

```lean
theorem carrier_size_not_forced (n : Nat) (h : 2 ≤ n) :
    ∃ s : System, s.Ω = Fin n ∧ PBirth s ∧ P s ∧ Q s
```

For every n ≥ 2 there is a system with exactly n possibilities satisfying the six conditions. The conditions therefore cannot fix the size of a carrier.

## `src/SplitSymmetry.lean`

```lean
theorem commutes_projector_iff (M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) :
    M * P3 = P3 * M ↔ M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0
```

A matrix commutes with the projector onto the three-dimensional block exactly when both off-diagonal blocks vanish. For unitaries this is U(3) × U(2).

```lean
theorem phi_mem ... : (phi A B z).1 ∈ unitaryGroup (Fin 3) ℂ ∧ (phi A B z).2 ∈ unitaryGroup (Fin 2) ℂ ∧
    (phi A B z).1.det * (phi A B z).2.det = 1
theorem phi_surjective (U V) (hU hV) (hdet : U.det * V.det = 1) :
    ∃ A B z, A ∈ specialUnitaryGroup (Fin 3) ℂ ∧ B ∈ specialUnitaryGroup (Fin 2) ℂ ∧ ‖z‖ = 1 ∧ phi A B z = (U, V)
theorem phi_kernel ... : phi A B z = (1, 1) ↔ z ^ 6 = 1 ∧ A = z ^ 2 • 1 ∧ B = (starRingEnd ℂ z) ^ 3 • 1
```

With `phi A B z = (z̄² A, z³ B)` on A ∈ SU(3), B ∈ SU(2), |z| = 1: the image lies in S(U(3) × U(2)), every element of S(U(3) × U(2)) is reached, and the kernel is the sixth roots of unity. So S(U(3) × U(2)) ≅ (SU(3) × SU(2) × U(1))/Z₆ with charges (−2, 3). The determinant-one condition is an input, as in the book.

## `src/FamilyCharges.lean`

```lean
theorem cubic_anomaly_free (y0 y1 y2 y3 y4 : R) (h : y0 + y1 + y2 + y3 + y4 = 0) :
    pairSum (fun x => x ^ 3) y0 y1 y2 y3 y4 + ((-y0) ^ 3 + (-y1) ^ 3 + (-y2) ^ 3 + (-y3) ^ 3 + (-y4) ^ 3) = 0
theorem linear_anomaly_free ... : pairSum id y0 y1 y2 y3 y4 + (-y0 + -y1 + -y2 + -y3 + -y4) = 0
```

For any traceless diagonal charge on F, the cubic and linear anomaly sums over Λ²F ⊕ F* vanish, in any commutative ring. The identity behind it is `cubic_identity`: Σ_{i<j}(yᵢ + yⱼ)³ − Σ yᵢ³ = 3(Σ yᵢ²)(Σ yᵢ).

```lean
theorem split_charges : lam2 = [-4, -4, -4, 1, 1, 1, 1, 1, 1, 6] ∧ dual = [2, 2, 2, -3, -3]
theorem weak_angle_three_eighths : (t3.map (· ^ 2)).sum / (q.map (· ^ 2)).sum = 3 / 8
theorem higgs_charge_forced (h : ℤ) : (1 + -4 + h = 0 ∧ 1 + 2 - h = 0 ∧ -3 + 6 - h = 0) ↔ h = 3
```

With charges (−2, 3) the ten states of Λ²F and five of F* carry the one-family inventory. The single unweighted trace over F gives 3/8. Given the family charges, neutrality of the three Yukawa couplings forces the scalar's charge to be 3, the charge of the support block. That the scalar couples this way is C5's premise.
