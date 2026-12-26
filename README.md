# Uniqueness of Descartes's Number Among Cube-Free Integers with < 7 Prime Factors

A Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization of the uniqueness theorem of
Banks, Güloğlu, Nevans, and Saidak (2008) for cube-free Descartes numbers with fewer than
seven distinct prime factors, prepared for the [Palomar Registry](https://palomar-registry.org/).

## Main Theorem

In `Challenge.lean` and `Solution.lean` (`namespace DescartesNumber`):

```lean
def descartesExample : ℕ := 198585576189

def IsDescartesFactorization (m w : ℕ) : Prop :=
  w.Composite ∧ Odd (m * w) ∧ Nat.Coprime m w ∧ σ 1 m * (w + 1) = 2 * m * w

def IsDescartesNumber (n : ℕ) : Prop :=
  ∃ m w : ℕ, n = m * w ∧ IsDescartesFactorization m w

theorem descartes_cubeFree_lt_seven_primeFactors_unique (n : ℕ)
    (hd : IsDescartesNumber n) (hcf : Powerfree 3 n) (hcard : n.primeFactors.card < 7) :
    n = descartesExample
```

Here $198585576189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$ with quasi-prime factor
$w = 22021 = 19^2 \cdot 61$.

## Architecture

- `Challenge.lean`: Trusted statement surface matching `FormalConjectures/Wikipedia/DescartesNumber.lean`.
- `Solution.lean`: Verbatim definitions and theorem statement proved via `DescartesCubeFreeLtSeven`.
- `DescartesCubeFreeLtSeven/Structure.lean`: 2-adic valuation analysis showing $\sigma_1(m)$ is odd,
  every $p \mid m$ has exact exponent $2$ ($m = \prod_{p \in S} p^2$), $w \mid \sigma_1(m)$, and
  $\#S + \#W \le 6$.
- `DescartesCubeFreeLtSeven/Abundancy.lean`: Pure $\mathbb{N}$ cross-multiplied abundance
  monotonicity, list majorization (`prod_ab_le_list`), and abundant-subset exclusions
  (`{3, 5, 7}`, `{3, 5, 13, 19}`, `{3, 5, 13, 31}`).
- `DescartesCubeFreeLtSeven/SmallOmega.lean`: Proof that $3 \in m.\mathrm{primeFactors}$, order-3
  characterization $q \mid p^2 + p + 1 \implies q = 3 \lor q \equiv 1 \pmod{3}$ over `ZMod q`,
  $w \equiv 1 \pmod{3}$, and 3-adic valuation count $\#\{p \in m.\mathrm{primeFactors} : p \equiv 1 \pmod{3}\} = 2$
  (forcing $\omega(m) \ge 3$ and partitioning $m.\mathrm{primeFactors} = \{3\} \sqcup S_1 \sqcup S_2$).
- `DescartesCubeFreeLtSeven/BranchCases.lean`: Complete case analysis over $13 \in W$ vs. $13 \in S$,
  isolating the unique valid configuration $S = \{3, 7, 11, 13\}$, $m = 9018009$, $w = 22021$.
- `DescartesCubeFreeLtSeven/Main.lean`: Top-level assembly for `Solution.lean`.
- `comparator.json` & `formalization.yaml`: Comparator configuration and Palomar `v0.4` metadata.

## Statement and related work

The target is [`DescartesNumber.descartes_cubeFree_lt_seven_primeFactors_unique`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/DescartesNumber.lean).
[Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DescartesNumber.descartes_cubeFree_lt_seven_primeFactors_unique.lean) also has a file for this theorem.
The verification below applies to the proof in this repository.

## Verification

```bash
python3 scripts/check-lean-sources.py
lake build
palomar-kit check --full
```
