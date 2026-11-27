# tuning-lean

Lean 4 / Mathlib formalization of the mathematics in
[Equal Pythagorean Temperament](https://spatiotemporal.io/clavitone.html#equalpythagoreantemperament).

The proofs are in [`TuningLean/EqualPythagorean.lean`](TuningLean/EqualPythagorean.lean)
and [`TuningLean/TwoStep.lean`](TuningLean/TwoStep.lean). They use no `sorry` and only
Lean's standard axioms.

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

## The two-step structure of the circle (`TwoStep.lean`)

Write `α = log₂(3/2)` and measure the `n`th fifth by its pitch within the octave,
`fract (n α)`. `TwoStep α N D m d m' d'` bundles the hypotheses for a circle of `N`
fifths over `D` octaves: `N = m + m'`, `D = d + d'`, the unimodular identity
`m D = d N + 1`, and a small comma, `N |N α − D| < 1`. Under those hypotheses:

| Theorem | Statement |
|---|---|
| `fract_eq`, `pos_lt_iff` | The `n`th fifth sits at sorted position `n D mod N` |
| `pos_mul` | Position `p` holds fifth `p m mod N`: the sorted circle is traversed by stepping `m` fifths |
| `step` | From every note but the highest, the next note up is fifth `(n + m) mod N`, nothing lies between, and the step is either the above-1 comma `m α − d` or the reciprocal below-1 comma `d' − m' α` |
| `floor_eq`, `octave` | The `n`th fifth spans `n D / N` octaves, and position `p` spans `p d mod D`: the octave counts step by `d` modulo `D` (7 modulo 31 in the 53-note circle) |
| `smallest` | Fifth `m` is the lowest note above the tonic, at `m α − d`: the best above-1 comma below `N` |
| `largest` | Fifth `m'` is the highest note, and the step back up to the octave is `d' − m' α`: the best below-1 comma below `N` |
| `twoStep_12`, `twoStep_41`, `twoStep_53`, `twoStep_359`, `twoStep_665` | The hypotheses hold for `α = log₂(3/2)` with (12, 7; 7, 4; 5, 3), (41, 24; 12, 7; 29, 17), (53, 31; 12, 7; 41, 24), (359, 210; 53, 31; 306, 179), (665, 389; 359, 210; 306, 179) |
| `log2_fifth_bounds` | `389/665 < log₂(3/2) < 9126/15601`, from exact comparisons of powers of 2 and 3 |

## Not yet formalized

* The general three-gap theorem: that for every `N` the sorted circle has at most three
  step sizes, and exactly two precisely when `N` is the sum of the previous above-1 and
  below-1 records. Here the record data is supplied as a hypothesis and checked for
  each circle, rather than derived from `α`.

## Building

```bash
# install elan first: https://lean-lang.org/install/
lake exe cache get   # download prebuilt Mathlib
lake build
```
