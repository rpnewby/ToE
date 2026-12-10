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
