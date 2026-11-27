# tuning-lean

Lean 4 / Mathlib formalization of the mathematics in
[Equal Pythagorean Temperament](https://spatiotemporal.io/clavitone.html#equalpythagoreantemperament).

All proofs are in [`TuningLean/EqualPythagorean.lean`](TuningLean/EqualPythagorean.lean).
They use no `sorry` and only Lean's standard axioms.

## Proven

Notation: `p = 3^12 / 2^19` is the Pythagorean comma, `s = p^(1/7)` is the Equal
Pythagorean octave stretch, and `κ(m, d) = (3/2)^m / 2^d` is the comma of a circle of
`m` fifths spanning `d` octaves.

| Theorem | Statement |
|---|---|
| `two_stretch_pow_seven` | `(2s)^7 = 3^12 / 2^12`: seven stretched octaves equal twelve pure fifths |
| `fifth_pure` | `(2s)^(7/12) = 3/2`: every equal-tempered fifth is pure |
| `circle_entry` | `(3/2)^i (2s)^(-o) = (2s)^((7i - 12o)/12)`: the Pythagorean and Equal forms agree for every circle-of-fifths entry |
| `comma_cancels`, `circle_closes` | The Equal Pythagorean comma is exactly 1 |
| `stretch_bounds` | `1.0019 < s < 1.002` (about 3.35 cents) |
| `log2_fifth_irrational` | `log₂(3/2)` is irrational: no circle of pure fifths closes on pure octaves |
| `comma_mul` | `κ(m₁, d₁) κ(m₂, d₂) = κ(m₁ + m₂, d₁ + d₂)`: a two-step circle's step ratio is its own comma |
| `steps_53`, `steps_359` | Exact checks: the 12 and 41 commas give the 53 comma; the 53 and 306 commas give the 359 comma |
| `unimodular` | `53·7 − 12·31 = −1`, `359·31 − 53·210 = −1`, and the modular inverses used to step through the sorted circles |

## Not yet formalized

That the sorted `N`-note circle with `N = m₊ + m₋` has exactly the two step sizes
`κ(m₊, d₊)` and `κ(m₋, d₋)⁻¹`, and is traversed by stepping `m₊` fifths modulo `N`.
This is the classical three-gap (Steinhaus) theorem specialized to `log₂(3/2)`.

## Building

```bash
# install elan first: https://lean-lang.org/install/
lake exe cache get   # download prebuilt Mathlib
lake build
```
