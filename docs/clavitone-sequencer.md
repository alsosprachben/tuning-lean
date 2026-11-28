# Clavitone Tuning Sequencer: Design Spec for Implementers

This document is for the agent building the tuning sequencer in the Clavitone app. It
defines the tuning model, the user controls, the readouts, and which parts are backed by
machine-checked proofs in this repository (`TuningLean/*.lean`). When this document and the
Lean files disagree, the Lean files are authoritative.

Background articles (on spatiotemporal.io, Clavitone section): *Equal Pythagorean
Temperament*, *Psycho-Acoustic Temperament Hierarchy (PATH)*, *Baroque Clavitone
Temperament*, *Romantic Meantone Clavitone Temperament*.

## 1. Units and constants

Work in **cents** internally (1200 per octave). The Lean files use octaves (base-2 logs);
multiply by 1200 to convert.

| Name | Definition | Cents |
|---|---|---|
| `P` pure fifth | 3/2 | 701.955001 |
| `L` pure major third | 5/4 | 386.313714 |
| Pythagorean third | 81/64 = 4P − 2 octaves | 407.820003 |
| `pyth` Pythagorean comma | 12P − 7 octaves | 23.460010 |
| `synt` syntonic comma | 81/80 | 21.506290 |
| `schisma` | 32805/32768 = pyth − synt | 1.953721 |
| `mean3` mean third | √(5/4 · 81/64) | 397.066859 |
| `helmX` schismatic third | 8192/6561 = 5 oct − 8P | 384.359993 |

`o` is the octave size: 1200 cents when pure, larger when stretched for a piano.

## 2. The core model: a circle of 12 fifths, two chains, one bridge

All three PATH temperaments are one structure (`TuningLean/HybridMean.lean`):

- 12 **positions** along the circle of fifths, `k = 0 … 11`, starting from the
  **center key** (see §3.1).
- **Chain one** occupies positions 0–5 and **chain two** positions 6–11. Each chain is pure
  fifths.
- A **bridge** third `X` ties position 2 to position 6. This sets where chain two sits.
- Two **gap fifths** absorb the comma: fifth 5 (position 5 → 6) and fifth 11 (11 → 0).

Pitch of each position, in cents above position 0 (this is `pos` in the Lean file):

```
pos(k) = k·P                          for k = 0..5
pos(k) = 2P + X + 2o + (k − 6)·P      for k = 6..11
pos(12) = 7o                          (closes the circle)
```

Fold each pitch into one octave (mod `o`) to get the scale. Fifth `k` is
`pos(k+1) − pos(k)`. Third `i` is the sum of fifths `i, i+1, i+2, i+3` (indices mod 12)
minus `2o`.

Proved facts the implementation can rely on and should unit-test against:

- `fifth_pure`: every fifth except 5 and 11 is exactly `P`.
- `fifth_gap1`: fifth 5 = `X + 2o − 3P`. `fifth_gap2`: fifth 11 = `5o − 7P − X`.
- `gaps_sum`: the two gaps' shortfalls from `P` add up to `12P − 7o` (the Pythagorean
  comma when `o` is pure), whatever `X` is.
- `third_pyth`: thirds 0, 1, 6, 7 are Pythagorean (with pure fifths around them).
- `third_bridge`: thirds 2, 3, 4, 5 all equal `X` exactly.
- `third_gap2`: thirds 8, 9, 10, 11 equal `3o − 4P − X`. With pure octaves that is the
  Pythagorean third less `schisma + (X − L)`: the further the bridge is from pure, the
  better these four thirds get, and vice versa.
- `thirds_sum`: in **any** closed circle of 12 fifths, the 12 thirds sum to `4o`. The
  average third is fixed (400 cents when octaves are pure). A temperament only chooses
  *which* thirds are good.

## 3. User controls

### 3.1 Center key (rotation)

Picks the note at position 0. Rotation moves the good thirds onto the keys the music
centers on; it never changes the set of interval sizes.

| Preset | Position 0 | Chain one | Chain two | Bridge |
|---|---|---|---|---|
| Romantic Meantone | C | C G D A E B | F♯ C♯ G♯ D♯ A♯ F | D–F♯ |
| Stretched Helmholtz | C | C G D A E B | F♯ C♯ G♯ D♯ A♯ F | D–F♯ |
| Baroque Clavitone | B♭ | B♭ F C G D A | E B F♯ C♯ G♯ D♯ | C–E |

UI suggestion: let the user pick the key the modulations center on, and map it to
position 2 (the bridge's lower note), so the good thirds fall on that key and its
neighbours on the sharp side. Confirm this mapping with the product owner; it is a design
choice, not a proved result.

### 3.2 Bridge type

A continuous value `X` (the bridge third, in cents) with named presets:

| Preset | `X` | Gap fifth 5 short by | Gap fifth 11 short by | Lean |
|---|---|---|---|---|
| Schismatic (Stretched Helmholtz) | `helmX` = 384.36 | pyth − 7·stretch | 0 | `helm_gaps` |
| Pure (Baroque) | `L` = 386.31 | synt = 21.51 | schisma = 1.95 | `bq_gaps` |
| Mean (Romantic Meantone) | `mean3` = 397.07 | synt/2 = 10.75 | synt/2 + schisma = 12.71 | `mean_gaps` |
| Pythagorean | 407.82 | 0 | pyth = 23.46 (a wolf) | follows from `fifth_gap1/2` |

(Gap values with pure octaves. "stretch" = `o − 1200`.)

**Valid range.** No fifth may be wider than pure (the limit theorems assume it). From
`fifth_gap1` and `fifth_gap2` that holds exactly when

```
5o − 8P  ≤  X  ≤  4P − 2o
```

so the slider should run from the schismatic third to the Pythagorean third (384.36 to
407.82 cents with pure octaves), with the named presets as detents. The four presets are
exactly the two endpoints, pure, and the midpoint (geometric mean) of pure and Pythagorean.

Why the mean is special (`mean_minimax`, `mean3_between`): of all values, the geometric
mean of two reference thirds minimizes the larger error from them, and sits exactly
synt/2 from each.

### 3.3 Octave size

Pure (1200) or stretched (piano). Stretch shifts the comma between the gaps
(`stretch_gaps`: two octaves' worth comes off the bridge gap and five off the other;
`helm_gaps`: Stretched Helmholtz's single tempered fifth carries pyth − 7·stretch). The
**limit theorems in §4 are proved only for pure octaves.** With stretch, show the meter
without the "proved maximum" marker, or label it as approximate.

### 3.4 Unison detune (listening parameter)

The detune between strings of a piano unison. It does not change the tuning; it changes
the beating and chorus the listener hears. Keep it separate from the tuning parameters,
and include it in any beat-rate readout.

### 3.5 Number and placement of gaps (extension, NOT yet proved)

The two-chain model is the case E(2,12) of a Euclidean distribution: two tempered fifths
spaced as evenly as possible in 12. The sequencer can generalize:

- `k` gap fifths placed by the Euclidean (Bjorklund) algorithm E(k,12), or by hand.
- E(1,12) gives Pythagorean with a wolf; E(12,12) with equal shares gives equal
  temperament.
- Each gap gets a share of the comma (even, or weighted).

What still holds for any placement, since these theorems take an arbitrary list of 12
fifths: `thirds_sum`, `good_thirds_bound`, `at_most_eight`, `at_most_four`, and Kersting's
Theorem 3 check (§4). What is **not** proved: the per-preset closed forms for `k > 2`.
Compute those numerically, and do not label them as verified.

## 4. Readouts

### 4.1 Thirds meter (proved ceiling)

Count thirds with `third_i ≤ L + t` for a tolerance `t` (default t = synt/2 = 10.75 cents;
thirds narrower than pure count as good). Display the count against the ceiling:

```
max good thirds = floor( 4·pyth / (synt − t) )       valid for t < synt
```

This is `good_thirds_bound`. Preconditions: pure octaves, the 12 fifths close on 7
octaves, and no fifth wider than `P`. Special cases:

- t = 0 → at most **4 pure** thirds (`at_most_four`). Reached by Baroque (`bq_four`) and
  Stretched Helmholtz (`helm_four`, its thirds are a schisma narrow).
- t = synt/2 → at most **8 good** thirds (`at_most_eight`). Reached by Romantic Meantone
  (`hm_eight`).

If any fifth is wider than pure, hide the ceiling. It does not apply.

### 4.2 Key-colour ring

Show each of the 12 thirds' deviation from pure, around the circle. Rotation (§3.1) should
visibly rotate the ring.

### 4.3 Fifths strip

The 12 fifths' deviation from `P` in cents. Flag any fifth wider than pure in red.

### 4.4 Semitones and chromatic order (Kersting's Theorem 3)

Order the 12 notes chromatically and list the 12 semitone sizes. Validity check
(`Kersting.Irregular.kersting_three`, condition (S2)): if every semitone is positive, the
note at chain position `k` is chromatic step `7k mod 12`, and the step after chromatic note
`i` is the semitone `ρ` at chain position `p(i)`. If any semitone is ≤ 0, warn: the notes
are out of chromatic order.

Expected semitones (pure octaves):

| Preset | Sizes (cents) | Lean |
|---|---|---|
| Romantic Meantone | 5 × 102.93, 5 × 100.98, 2 × 90.22 | `rm_semitones` |
| Baroque Clavitone | 5 × 135/128 (92.18), 5 × 16/15 (111.73), 2 × 256/243 (90.22) | `bq_semitones` |

For a regular tuning (all fifths equal), intervals come in at most two sizes
(`TwoStep.pairs`, `Kersting.kersting_pairs`).

### 4.5 Beat rates

For a chosen register, show the beat rate of each third and fifth, including the unison
detune. This uses the app's piano model. **No proofs cover it.**

## 5. Inverse mode

The user picks the keys whose thirds matter, and a solver chooses rotation, bridge type,
and (in the extension) gap placement. Check feasibility before searching: asking for more
than `floor(4·pyth / (synt − t))` good thirds is impossible, and the refusal can say why
(e.g. "at most 4 thirds can be pure with pure octaves").

## 6. The time axis

A sequence is a list of steps. Each step covers a span of the piece (bars or beats) and
holds its own center key, and optionally its own bridge and octave. Transition modes
between steps:

- **switch**: change at the step boundary
- **glide**: interpolate pitches over N beats
- **sounding-safe**: retune only notes that are not sounding, so held chords do not bend

Interpolating `X` between two valid values stays valid (the valid range is an interval).
Changing the center key moves notes by whole positions, so glide by pitch, not by
position.

## 7. Test vectors (pure octaves)

Use these as unit tests. Tolerance 1e-6 cents.

- Romantic Meantone (`X = mean3`): fifths 5 and 11 = 691.201856 and 689.248135; thirds 2–5
  = 397.066859; thirds 8–11 = 395.113138; thirds 0, 1, 6, 7 = 407.820003; good thirds at
  t = synt/2: 8.
- Baroque (`X = L`, rotated to B♭): thirds on C, G, D, A = 386.313714 (pure); on F♯, C♯,
  G♯, D♯ = 405.866283; on B♭, F, E, B = 407.820003; pure thirds: 4.
- Stretched Helmholtz (`X = helmX`, pure octaves): fifth 11 = 701.955001; fifth 5 =
  678.494990; thirds 2–5 = 384.359993.
- Any input: the 12 thirds sum to 4800 cents; the 12 fifths sum to 8400 cents.

## 8. Claims the app must not make

- That a tuning "sounds better". The proofs cover interval arithmetic, not perception. The
  psychoacoustic claims in the PATH article are not formalized.
- That a particular piano falls in the PATH "Goldilocks zone". Not formalized.
- That the readouts for stretched octaves or `k > 2` gaps are verified.

## 9. Proof index

| Topic | File | Theorems |
|---|---|---|
| Circle model, bridges, gaps | `TuningLean/HybridMean.lean` | `pos`, `fifth_*`, `gaps_sum`, `mean_gaps`, `third_*`, `stretch_gaps` |
| Thirds budget and limits | `TuningLean/HybridMean.lean` | `thirds_sum`, `good_thirds_bound`, `at_most_eight`, `at_most_four`, `hm_eight` |
| Stretched Helmholtz | `TuningLean/HybridMean.lean` | `helmX`, `helm_gaps`, `helm_thirds`, `helm_four` |
| Baroque Clavitone | `TuningLean/Baroque.lean` | `bq_gaps`, `bq_thirds`, `bq_four`, `bq_semitones`, `bq_kersting` |
| Romantic Meantone semitones | `TuningLean/Semitones.lean` | `rm_semitones`, `rm_S2`, `rm_kersting` |
| Chromatic order | `TuningLean/Kersting.lean` | `Irregular.kersting_three` and its converse |
| Two interval sizes | `TuningLean/Pairs.lean` | `TwoStep.pairs`, `Kersting.kersting_pairs` |
| Equal Pythagorean, chains | `TuningLean/TwoStep.lean`, `TuningLean/Chains.lean` | see `README.md` |
