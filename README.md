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

## The two-step structure of comma space (`TwoStep.lean`)

Write `α` for the base-2 logarithm of an interval (`α = log₂(3/2)` for the fifth) and
measure the `n`th note of a circle by its pitch within the octave, `fract (n α)`.
`TwoStep α N D m d m' d'` bundles the hypotheses for a circle of `N` intervals over `D`
octaves: `N = m + m'`, `D = d + d'`, the unimodular identity `m D = d N + 1`, the comma of
`m` over `d` above 1/1 (`d < m α`), and the comma of `m'` over `d'` below 1/1
(`m' α < d'`). Under those hypotheses:

| Theorem | Statement |
|---|---|
| `fract_eq`, `pos_lt_iff` | The `n`th note sits at sorted position `n D mod N` |
| `pos_mul` | Position `p` holds note `p m mod N`: the sorted circle is traversed by stepping `m` intervals |
| `step` | From every note but the highest, the next note up is note `(n + m) mod N`, nothing lies between, and the step is either the above-1 comma `m α − d` or the reciprocal below-1 comma `d' − m' α` |
| `floor_eq`, `octave` | The `n`th note spans `n D / N` octaves, and position `p` spans `p d mod D`: the octave counts step by `d` modulo `D` (7 modulo 31 in the 53-note circle) |
| `smallest` | Note `m` is the lowest note above the tonic, at `m α − d`: the best above-1 comma below `N` |
| `largest` | Note `m'` is the highest note, and the step back up to the octave is `d' − m' α`: the best below-1 comma below `N` |

**Comma space.** `CommaSpace α` generates circles from the 2-note circle: whichever side
of 1/1 a circle's comma falls on, it becomes the new record on that side, and the next
circle is the sum of the two records.

| Theorem | Statement |
|---|---|
| `CommaSpace.twoStep` | Every circle of comma space has the two-step structure, for any interval with `0 < α < 1` |
| `CommaSpace.next` | For an irrational interval, comma space never ends |
| `CommaSpace.twoStep_fifth`, `CommaSpace.next_fifth` | The same for the fifth, whose comma space is 2, 3, 5, 7, 12, 17, 29, 41, 53, 94, 147, 200, 253, 306, 359, 665, … |
| `commaSpace_12`, `commaSpace_41`, `commaSpace_53`, `commaSpace_359`, `commaSpace_665` | Those circles are in the comma space of the fifth, with their records (12: 7 and 5; 41: 12 and 29; 53: 12 and 41; 359: 53 and 306; 665: 359 and 306) |
| `log2_fifth_bounds` | `389/665 < log₂(3/2) < 9126/15601`, from exact comparisons of powers of 2 and 3 |

## Not yet formalized

* That every circle *outside* comma space has three step sizes (the rest of the
  three-gap theorem).
* That comma space is exactly the convergents and semiconvergents of the continued
  fraction of `α`.

## Building

```bash
# install elan first: https://lean-lang.org/install/
lake exe cache get   # download prebuilt Mathlib
lake build
```
