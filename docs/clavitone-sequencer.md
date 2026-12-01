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

On pure octaves, all three PATH temperaments are one structure
(`TuningLean/HybridMean.lean`). On stretched octaves they also differ by the **route** between
the chains (§3.6): the formula below is then the `fifth` route with one uniform octave `o`.

- 12 **positions** along the circle of fifths, `k = 0 … 11`. Position 0 is the chain's
  starting note; the key's tonic sits at position 3 (see §3.1).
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

### 3.1 Key (rotation)

The key picks the rotation. Rotation moves the good thirds onto the keys the music centers
on. On pure octaves it never changes the set of interval sizes. On a piano's octaves it
does: the stretch differs by register, so a tuning must be rebuilt from its starting note
(§3.6), not rotated.

**Rule: put the key's tonic at position 3.** The chain then starts three fifths flat of the
key (`start = key − 3 fifths`), and the bridge ties the key's IV to its vi. For G: the
chain starts on B♭ and the bridge is C–E. This is proved (`home_key` in
`TuningLean/HomeKey.lean`), for any bridge, on pure octaves, and on a uniform stretched
octave for the `fifth` route only (§3.6 gives what changes on the other routes):

- The chords I, IV, V, iii and vi all have **pure fifths**.
- All six major and minor chords of the key (I, IV, V, ii, iii, vi) have the major third
  **exactly `X`**. (A minor chord's major third is the one between its third and its
  fifth: G–B inside E minor.)
- Only **ii** is hurt: its fifth is the gap fifth 5, narrow by `(4P − 2o) − X`. The major
  chord on II shares that fifth.

Tonic at position 2 or 4 is worse: at 2 the IV chord has a Pythagorean third, and at 4 the
V chord's fifth is the gap.

**Every design serves exactly two keys, a tritone apart** (`far_key`, `served_keys`). The
tonic at position 9 is a second home key with the same shape: pure fifths on I, IV, V, iii,
vi, its own ii on the other gap (fifth 11), and all six major thirds equal to the *mirror*
of the bridge, `3o − 4P − X` (§3.2). Positions 3 and 9 are the only tonics whose I, IV, V
all have pure fifths and thirds narrower than Pythagorean.

| Preset | Position 0 | Chain one | Chain two | Bridge | Near key (pos 3) | Far key (pos 9) |
|---|---|---|---|---|---|---|
| Romantic Meantone | C | C G D A E B | F♯ C♯ G♯ D♯ A♯ F | D–F♯ | A (thirds 397.07) | E♭ (thirds 395.11) |
| Stretched Helmholtz | C | C G D A E B | F♯ C♯ G♯ D♯ A♯ F | D–F♯ | A (thirds 384.36) | E♭ (thirds 407.82) |
| Baroque Clavitone | B♭ | B♭ F C G D A | E B F♯ C♯ G♯ D♯ | C–E | G (thirds 386.31, just) | C♯ (thirds 405.87) |

The existing `@key` suffix names the chain's starting note (position 0). Keep that grammar
for exact tables, and convert from the key picker with `start = key − 3 fifths`.

### 3.2 Bridge type

A continuous value `X` (the bridge third, in cents) with named presets:

| Preset | `X` | Gap fifth 5 short by | Gap fifth 11 short by | Lean |
|---|---|---|---|---|
| Schismatic (Stretched Helmholtz) | `helmX` = 384.36 | pyth − 7·stretch | 0 | `helm_gaps` |
| Pure (Baroque) | `L` = 386.31 | synt = 21.51 | schisma = 1.95 | `bq_gaps` |
| Mean (Romantic Meantone) | `mean3` = 397.07 | synt/2 = 10.75 | synt/2 + schisma = 12.71 | `mean_gaps` |
| Pythagorean | 407.82 | 0 | pyth = 23.46 (a wolf) | `fifth_gap1`, `fifth_gap2` |

(Gap values with pure octaves. "stretch" = `o − 1200`.)

**Valid range.** No fifth may be wider than pure (the limit theorems assume it). That holds
exactly when (`narrow_iff`)

```
5o − 8P  ≤  X  ≤  4P − 2o
```

so the slider runs from the schismatic third to the Pythagorean third (384.36 to 407.82
cents with pure octaves), with the named presets as detents.

**The slider is a mirror** (`mirror`, `rotate_six`, `rotate_six_third`, `mirror_valid`).
Define `mirror(X) = 3o − 4P − X` (792.18 − X with pure octaves). The circle with bridge `X`,
rotated by six fifths (a tritone), is exactly the circle with bridge `mirror(X)`: the two
gaps swap and the near and far groups of thirds swap. Consequences:

- The mirror's fixed point is the **midpoint** `(3o − 4P)/2` = **396.09** with pure
  octaves. There the two gaps are equal (pyth/2 each) and the two keys are equally good
  (`mirror_eq_self`, `midpoint_eq`, `HybridMean.even_split`).
- **Below the midpoint the near key (position 3) has the better thirds; above it the far
  key (position 9) does** (`near_closer_iff`, pure octaves). The near thirds exceed the far
  thirds by `2X − (3o − 4P)` (`near_sub_far`).
- KEY plus an `X` from 384.36 to 396.09 covers every two-chain design exactly once. An `X`
  above the midpoint is the same tuning as `mirror(X)` on the key a tritone away. The
  Pythagorean preset is the mirror of the schismatic one.
- The presets are ordered schismatic < pure < midpoint < mean < Pythagorean
  (`bridge_order`). So Stretched Helmholtz and Baroque favour the near key. Romantic
  Meantone favours the far key (E♭ over A), by one schisma (1.95 cents).

So the picker must take `X` into account when it reports the "best key": position 3 for
`X` below 396.09, position 9 above it.

**One key or two: the eight-good-thirds window** (`good_count`, `eight_good_iff`,
`four_good_of`; pure octaves, tolerance synt/2). The count of good thirds depends on `X` in
steps:

```
good thirds = (4 if X ≤ mean3 else 0) + (4 if X ≥ mean3 − schisma else 0)
```

- **Eight** exactly when `395.113138 ≤ X ≤ 397.066859`: a window one schisma (1.95 cents)
  wide, centred on the midpoint 396.09 (`window_centre`). Its top edge is the mean third
  (Romantic Meantone) and its bottom edge is the mean third's mirror (`mirror_mean3`).
- **Four** everywhere else: the near key's four below the window, the far key's four above.
- The four Pythagorean thirds are never good.

So the balance control really offers two regimes: one key with very good thirds (`X` from
schismatic up to the window), or two keys with good thirds (`X` in the window). For a valid
bridge no third is as much as synt/2 narrower than pure (`third_gt`), so "good" here does
mean within half a syntonic comma of pure on either side.

**What `X` trades.** Each cent added to `X` takes a cent off the far key's thirds. `X` =
pure makes the near key's I, IV, V fully just (4:5:6) and leaves the far key's thirds a
schisma short of Pythagorean. Moving `X` toward the midpoint gives up purity in the near
key to improve the far key by the same amount. It also moves the comma: the near key's ii
fifth is narrow by `(4P − 2o) − X` and the far key's ii fifth by `X − (5o − 8P)`. With `X`
pure those are 21.51 (a syntonic comma, in the **near** key's ii) and 1.95 cents.

Why the mean is special (`mean_minimax`, `mean3_between`): of all values, the geometric
mean of two reference thirds minimizes the larger error from them, and sits exactly
synt/2 from each.

### 3.3 Octave size

Pure (1200) or stretched (piano). The circle of fifths spans seven octaves, so stretch
takes seven octaves' worth of the comma off the fifths. **Which fifths get it depends on the
route** (§3.6). The **limit theorems in §4, the mirror, the served keys, and the eight-good
window are proved only for pure octaves.** With stretch, show the meter without the "proved
maximum" marker, or label it as approximate.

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

### 3.6 Route (how chain two is reached)

The route is the sequence of intervals that carries the tuning from chain one to chain two.
It is a parameter in its own right (`TuningLean/Routes.lean`).

**Why it matters.** A rational 4th is a 5th less a *pure* octave, not less a stretched one.
So "down an octave and a rational 4th" lands one octave's stretch higher than "up a 5th and
down two octaves". On pure octaves every route gives the same notes (`Tuned.eq_pure`), and
the route can be ignored.

**Level 1: one uniform stretch.** Let every octave be `o = 1200 + σ` cents. Then every
fifth is its pure-octave size plus a whole number of stretches, its **share**, and the
twelve shares always add up to seven (`Tuned.fifth_eq`, `share_sum`):

```
fifth k = (pure-octave fifth k) + share[k] · σ          Σ share[k] = 7
third i = (pure-octave third i) + (share[i] + share[i+1] + share[i+2] + share[i+3] − 2) · σ
```

The shares follow from how each interval is tuned:

- A chain link tuned as a rational **5th** takes 0. Tuned as a rational **4th** it takes 1,
  so its 5th is one stretch wide. Tuned as a rational **12th** it takes −1.
- The **near gap** takes 2 if the bridge is tuned as a 3rd and 1 if as a 10th, less 1 for
  each of the three links under the bridge that is tuned as a 4th.
- The **far gap** takes whatever is left of the seven.
- With **no bridge**, one chain of eleven rational 5ths puts all seven on its one gap
  (`Chained.gap`).

| Route | As tuned | Shares, positions 0–5 | Shares, positions 6–11 | Lean |
|---|---|---|---|---|
| `fifth` | bridge third, a 5th up, two octaves down (Romantic Meantone) | 0 0 0 0 0 **2** | 0 0 0 0 0 **5** | `fifth_route` |
| `fourth` | bridge third, an octave down, a rational 4th down (Baroque) | 0 0 0 0 0 **2** | **1** 0 0 0 0 **4** | `fourth_route` |
| `octaves` | no bridge third: chain two's top down three octaves (Stretched Helmholtz) | 0 0 0 0 0 **7** | 0 0 0 0 0 **0** | `octaves_route` |

Consequences to show in the app:

- `fifth`: every chain fifth stays rational; the four near thirds stay exactly `X`; the far
  thirds widen by 3σ; the Pythagorean thirds narrow by 2σ.
- `fourth`: the link tuned as a 4th (E–B in Baroque) is σ **wide** as a 5th. Only the bridge
  third itself is `X`; the other three near thirds are `X + σ`; the far thirds widen by 2σ
  (`fourth_route_thirds`). The far gap turns wider than pure once 4σ exceeds its pure-octave
  narrowing (for the pure bridge, once σ exceeds about half a cent).
- `octaves`: the far gap's fifth is rational; the near gap takes all seven; no third is
  tuned, so the bridge third comes out as `5o − 8P`, the schismatic third plus 5σ.
- Other routes are possible and are covered by the same rule (`tuned_of_shares`): for
  example a bridge tuned as a 10th gives 1 and 6, and tuning all ten links as 4ths gives
  each link 1 and the gaps −1 and −2, which makes the gaps worse.

**Level 2: each octave its own stretch.** On a real piano the stretch differs by register.
Write `stretch(n)` for the stretch of the octave above key `n`. Then each interval is its
pure-octave size plus the stretches of the *particular* octaves its route crosses; the
share of level 1 is the count of those octaves. For the three routes as their generators
tune them (MIDI key numbers; C4 = 60):

| Route | Interval | Pure-octave size plus | Lean |
|---|---|---|---|
| `fifth` from C3 | near gap B3–F♯4 | stretch(59) + stretch(71) | `FifthRoute.near_gap` |
| | far gap F4–C5 | stretch(48) + stretch(60) + stretch(49) + stretch(61) + stretch(65) | `FifthRoute.far_gap` |
| `fourth` around C4 | 5th E3–B3 | stretch(47) | `FourthRoute.wide_fifth` |
| | near gap A3–E4 | stretch(57) + stretch(69) | `FourthRoute.near_gap` |
| | far gap D♯4–A♯4 | stretch(46) + stretch(58) + stretch(52) + stretch(63) | `FourthRoute.far_gap` |
| | third G3–B3 (from `X`) | stretch(47) + stretch(55) − stretch(52) | `FourthRoute.third_g` |
| `octaves` from C♯3 | near gap B3–F♯4 | stretch(42) + stretch(54) + stretch(48) + stretch(60) + stretch(72) + stretch(59) + stretch(71) | `OctavesRoute.near_gap` |
| | 5th F4–C5 (from rational) | stretch(65) − stretch(72) | `OctavesRoute.far_fifth` |

In general an interval moved up an octave changes by the difference of the stretches at
its two ends (`interval_up_octave`). So on a real piano an interval has a different size in
each octave, there is no single circle of twelve fifths, and a tuning built from a different
starting note is a different tuning. Compute tables from the generator's actual steps; use
the shares to explain them.

**Level 3: what a property of the stretch buys.**

- **Uniform** (every octave the same): intervals are the same in every octave
  (`uniform_interval`), and level 1 holds exactly (`FifthRoute.uniform`,
  `FourthRoute.uniform`, `OctavesRoute.uniform`).
- **In range on a set of keys** (`InRange p a b lo hi`: the octaves above keys `lo` to `hi`
  stretch by between `a` and `b`; nothing is assumed about any other octave). This is the
  method "limit the inharmonicity to a range, then compute the two extremes":
  - Compute the tuning twice, at the uniform stretches `a` and `b`. Every gap of a route
    then lies between its two computed sizes: an interval with share `n ≥ 0` lies between
    its pure-octave size plus `n·a` and plus `n·b` (`FifthRoute.bounded`,
    `FourthRoute.bounded`, `OctavesRoute.bounded`).
  - The range each route needs is only the octaves it crosses: keys 48–71 (C3 to B4) for
    `fifth`, 46–69 for `fourth`, 42–72 for `octaves`. Notes outside may be out of range
    (the top octave, the wound bass) without affecting these claims. Say so in the UI:
    which keys the claim covers, and that nothing is claimed for the rest.
  - **Caveat: mixed signs.** An interval that takes its octaves with both signs is *not*
    bounded by the two uniform extremes. The `fourth` route's third on G is
    `X + stretch(47) + stretch(55) − stretch(52)`: it lies between `X + 2a − b` and
    `X + 2b − a`, a further `b − a` to either side of the extremes `X + a` and `X + b`.
    For such intervals compute all the corners, or widen the two extremes by `b − a` per
    opposing octave.
  - Within range, the stretch only helps the `fifth` route's gaps: if `a ≥ 0` and `2b` and
    `5b` are no more than the gaps' pure-octave narrowings, both gap fifths are at least
    as wide as on pure octaves and neither is wider than pure (`FifthRoute.eased`). For
    the mean bridge that is `b ≤ 2.54` cents per octave.
  - Across registers: an interval and its copy `m` octaves higher, both inside the notes
    the in-range octaves span, differ by at most `m·(b − a)`
    (`interval_register_bound`).
- **A range of inharmonicity** gives a range of stretch. With octaves tuned to the lower
  string's 2nd partial, a string with coefficient `c` stretches its octave by
  `octStretch(c) = log2(1 + 3c/2)` octaves, which grows with `c`. So coefficients between
  `cl` and `ch` on keys `lo` to `hi` give `InRange p octStretch(cl) octStretch(ch) lo hi`
  (`inRange_of_inharmonicity`). At the Equal Pythagorean coefficient `c* ≈ 0.001292` each
  octave stretches by a seventh of the Pythagorean comma, 3.351 cents (`octStretch_cStar`).
  With coefficients between 0 and `c*` from F♯2 to C5, Stretched Helmholtz's one tempered
  fifth lies between the Pythagorean wolf (harmonic strings) and a rational fifth (Equal
  Pythagorean, all twelve fifths rational) (`OctavesRoute.span`). That is the route's
  whole span, a Pythagorean comma wide. It is not a zone; do not present it as one.
- **In small commas: each preset's zone is measured in schismas.** At the stretch of real
  strings, a fraction of a cent to a cent or so per octave in the middle of the keyboard,
  each preset pays off a schisma (1.953721 cents), not a Pythagorean comma. With `s` the
  stretch per octave, in cents, on a uniform stretch:

  | Preset | Interval | Size | Landmark |
  |---|---|---|---|
  | Stretched Helmholtz | thirds on D, A, E, B | pure − schisma + 5s | pure at `s = schisma/5 = 0.3907` |
  | Stretched Helmholtz | fifth B–F♯ | 3/2 − syntonic − schisma + 7s | exactly a syntonic comma narrow at `s = schisma/7 = 0.2791` |
  | Baroque Clavitone | fifth D♯–A♯ | 3/2 − schisma + 4s | pure at `s = schisma/4 = 0.4884`, wide beyond |
  | Baroque Clavitone | fifth A–E | 3/2 − syntonic + 2s | |
  | Baroque Clavitone | fifth E–B | 3/2 + s | |
  | Romantic Meantone | fifth B–F♯ | 3/2 − syntonic/2 + 2s | equal to F–C at `s = schisma/3 = 0.6512` |
  | Romantic Meantone | fifth F–C | 3/2 − syntonic/2 − schisma + 5s | |

  Proved as `OctavesRoute.pure_iff`, `OctavesRoute.synt_iff`, `FourthRoute.pure_iff`,
  `FifthRoute.balanced_iff`. With a range of stretch `a` to `b` in place of `s`, each size
  lies between its values at `a` and `b` (`FifthRoute.commas`, `FourthRoute.commas`,
  `OctavesRoute.commas`), on the keys of the previous bullet.
- **Each preset's zone.** Each landmark interval is closer than on pure octaves exactly
  from no stretch to twice its landmark stretch (uniform stretch):

  | Preset | Interval | Exact at | Zone, cents per octave |
  |---|---|---|---|
  | Stretched Helmholtz | thirds on D, A, E, B vs pure | 0.390744 | 0 to 0.781488 |
  | Baroque Clavitone | fifth D♯–A♯ vs 3/2 | 0.488430 | 0 to 0.976860 |
  | Romantic Meantone | B–F♯ vs F–C | 0.651240 | 0 to 1.302481 |

  Proved as `OctavesRoute.zone_iff`, `FourthRoute.zone_iff`, `FifthRoute.zone_iff`. Note
  by note: `OctavesRoute.zone` and `FourthRoute.zone` need only stretches between 0 and
  the zone's upper edge on their keys. `FifthRoute.zone` needs more, because the two gaps
  take different octaves: stretches between `a` and `b` with `2b ≤ 5a` and
  `5b ≤ 2a + 2·schisma`.
- **The Stretched Helmholtz zone.** Its four schismatic thirds are closer to pure than on
  pure octaves exactly when `0 < s < 2·schisma/5 = 0.7815` cents per octave
  (`OctavesRoute.zone_iff`), a zone centred on the stretch that makes them pure. In
  coefficients that is `0 < c < cHelmUp`, with `cHelmUp` between 0.0003 and 0.000302 and
  the centre `cHelm` between 0.00015 and 0.000151 (`helm_zone_iff`, `cHelm_bounds`,
  `cHelmUp_bounds`). It is about a ninth as wide as the Equal Pythagorean zone
  (`c* ≈ 0.001292`, upper edge 0.002586). Per note, not uniform: if the octaves above F♯2
  to C5 each stretch by between 0 and 0.7815 cents, the thirds A3–C♯4, B3–D♯4, D4–F♯4 and
  E4–G♯4 are each within a schisma of pure, and B3–F♯4 is between 23.46 and 17.99 cents
  narrow: a syntonic comma, to within a schisma below and 1.8 schismas above
  (`OctavesRoute.zone`, `OctavesRoute.goldilocks`). The app can show this as a meter: where
  the measured stretch of those octaves falls between 0 and 0.78 cents.
- **Rising** (stretch never decreases up the keyboard): no interval narrows when moved up
  an octave (`monotone_interval`). A real piano's stretch is not rising over the whole
  keyboard (it also grows in the wound bass strings), so apply this only within a range
  where it is.

### 3.7 Stretch shares (spreading the stretch)

The octave stretch is a second comma, with the opposite sign. Twelve fifths span seven
octaves, so seven stretches land among the twelve fifths, and the gaps carry the
Pythagorean comma less those seven. The route is the tempering of that second comma. Offer
it as a dial, the way a well temperament offers where the comma goes.

**The dial.** `shares[0..11]`: twelve numbers that add up to seven. Every whole-number
choice is tuned by some route (`spread_realised`). Halves are available only through a
midpoint reference (below). Each share is tuned like this:

| Share on a chain link | Tune the link as | Its 5th inside the octave |
|---|---|---|
| 0 | rational 5th, `3/2` | rational |
| +1 | rational 4th, `4/3` | one stretch wide |
| −1 | rational 12th, `3/1` | one stretch narrow |
| `n` | `3/2 · 2^(−n)` | `n` stretches wide |

The two gaps take what is left of the seven. The bridge is tuned across
`jb = 2 − (shares[2] + shares[3] + shares[4] + shares[5])` octaves, and inside the octave
the bridge third is `X − jb·σ` (`Tuned.bridge_eq`). So the bridge third stays exactly `X`
exactly when the four fifths under it take two stretches. Either enforce that sum, or show
the shifted bridge.

**Readouts.** The fifths and thirds follow the formulas of 3.6. Add one readout, the
**balance stretch**. With the mean bridge the two gap fifths differ by
`schisma − (shares[11] − shares[5])·σ` (`Tuned.gap_diff`), so they are equal at
`σ = schisma / (shares[11] − shares[5])` (`Tuned.balanced_iff`):

| Route, mean bridge | B–F♯ | F–C | Elsewhere | Balance, cents per octave | Lean |
|---|---|---|---|---|---|
| bridge by ear via B4 (`m = 1`) | 1.5 | 5.5 | none | 0.488430 | `half_balanced_iff`, `FifthRoute.ear_balanced_iff` |
| `fifth` | 2 | 5 | none | 0.651240 | `fifth_route_balanced_iff` |
| `fourth` | 2 | 4 | 1 on position 6 | 0.976860 | `fourth_route_balanced_iff` |
| bridge tuned an octave down (`jb = −1`) | 3 | 4 | bridge third `X + σ` | 1.953721 | `octave_bridge_balanced_iff` |

Given a measured stretch for the middle register, show each route's balance point and mark
the nearest. Do not switch routes automatically: a route changes which fifths are rational.

**Half shares: the bridge reference `m`.** A mean bridge is set halfway between the pure
third and a Pythagorean reference. If the path to that reference crosses `m` stretched
octaves, the reference is `m` stretches flat, the bridge is the mean third less `m·σ/2`,
and on the `fifth` route the gaps take `2 − m/2` and `5 + m/2` (`half_shares`), balancing at
`σ = schisma / (3 + m)` (`half_balanced_iff`).

| `m` | Path to the Pythagorean F♯4 | Bridge | Gap shares |
|---|---|---|---|
| 0 | rational 4ths only: E5 down a 4th to B4, down a 4th to F♯4; or set numerically | mean third | 2 and 5 |
| 1 | B5 down an octave to B4, down a 4th (the article's by-ear Phase 2) | mean − σ/2 | 1.5 and 5.5 |
| 2 | B5 down two octaves to B3, up a 5th | mean − σ | 1 and 6 |

Every table the app emits for a mean bridge must state its `m`. The model in `path.py`
uses `m = 0`. The by-ear procedure in the Romantic Meantone article gives `m = 1`
(`midpoint_bridge`), a different tuning on a piano: per octave, B3–F♯4 takes the octave
above B3 and half of the one above B4, and F4–C5 takes its five octaves and the other half
(`FifthRoute.ear_gaps`); its zone is 0 to half a schisma (`FifthRoute.ear_zone_iff`).

**One chain.** The `octaves` route puts all seven stretches on B–F♯. The same chain tuned
inside one octave, by 5ths up and 4ths down from F♯3, puts one stretch on each of seven
fifths, at positions 0, 2, 4, 5, 7, 9, 11 (C–G, D–A, E–B, B–F♯, C♯–G♯, D♯–A♯, F–C), and
leaves the other five rational (`in_octave_chain`). That is the most even whole-number
spread.

**Limits.**

- The unit is a whole octave's stretch, or half of one through a midpoint. A comma can be
  split in any fraction; the stretch cannot.
- On a real piano each unit is a particular octave (level 2 of 3.6), so the dial is which
  octaves, not only how many. Low octaves stretch less than high ones.
- A nonzero share on a chain link costs that fifth its rational size inside the octave.
- `spread_realised` and the balance points are for a uniform stretch.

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

**Two keys must be a tritone apart.** In the two-chain model the two served keys are always
six fifths apart (`served_keys`): G with C♯/D♭, A with E♭. For such a pair, `X` sets the
balance, and the midpoint 396.09 serves both equally. A request like "G and E♭" (four
fifths apart) cannot be met by any `X`. Refuse with that reason, and offer the nearest
tritone pair or, when it exists, a design with more gaps (§3.5, unproved).

## 6. The time axis

A sequence is a list of steps. Each step covers a span of the piece (bars or beats) and
holds its own center key, and optionally its own bridge and octave. Transition modes
between steps:

- **switch**: change at the step boundary
- **glide**: interpolate pitches over N beats
- **sounding-safe**: retune only notes that are not sounding, so held chords do not bend

Interpolating `X` between two valid values stays valid (the valid range is an interval).
Changing the key moves notes by whole positions, so glide by pitch, not by position.

**How many notes a key change retunes** (same `X` and octave before and after; pure
octaves, or one uniform stretched octave on the `fifth` route; on a real piano the tuning
is rebuilt from the new start, and every note may move a little):

- **Up one fifth: exactly two notes** (`step_fifth`). Measured
  from any of the other ten notes, the old starting note (old position 0) rises by the far
  gap's shortfall, `P − fifth 11`, and the note at old position 6 rises by the near gap's
  shortfall, `P − fifth 5`. The other ten notes keep their pitch, including the old and new
  tonics. In general each note moves by the shortfall of the fifth just below it
  (`step_fifth_shortfall`). Example, `X` pure, key G → D: B♭ rises 1.953721 cents and E
  rises 21.506290 cents.
- **Down one fifth:** the reverse. The notes at old positions 11 and 5 fall by the far and
  near gap shortfalls.
- **`j` fifths (`j` ≤ 5):** `2j` notes, by repeating the step. Old positions `0 … j−1`
  rise by the far shortfall and `6 … 5+j` by the near shortfall.
- **A tritone (six fifths):** no retuning is needed if `X` is replaced by `mirror(X)`; it
  is the same tuning (§3.2). Keeping `X` instead moves chain one against chain two by the
  difference of the two gaps.

Anchor the reference pitch on a note that does not move (the new tonic always qualifies
for a step of one fifth). This makes **sounding-safe** transitions cheap: a step of a
fifth only has to wait for two notes to be silent.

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
- Mirror: for any valid `X`, fifth `(k + 6) mod 12` with bridge `X` equals fifth `k` with
  bridge `792.179997 − X`, and likewise for thirds.
- Midpoint `X = 396.089998`: both gap fifths = 690.224996 (pyth/2 narrow); thirds 2–5 and
  8–11 all = 396.089998.
- Key rule: for key G, start = B♭ and the bridge is C–E; for key A, start = C and the
  bridge is D–F♯.
- Good thirds at tolerance synt/2: `X` = 395.0 → 4; 395.2 → 8; 396.09 → 8; 397.0 → 8;
  397.2 → 4. Window edges 395.113138 and 397.066859.
- Key step G → D with `X` pure (start B♭ → F, pitches measured from G): B♭ +1.953721, E
  +21.506290, the other ten notes unchanged.

## 8. Claims the app must not make

- That a tuning "sounds better". The proofs cover interval arithmetic, not perception. The
  psychoacoustic claims in the PATH article are not formalized.
- That a particular piano falls in the PATH "Goldilocks zone", or in the Stretched
  Helmholtz zone. The zones are proved; whether a piano is in one is a measurement.
- That Stretched Helmholtz's tempered fifth is anywhere near pure at a piano's stretch. In
  its zone it stays about a syntonic comma narrow.
- That the readouts for `k > 2` gaps are verified.
- That the pure-octave results hold on stretched octaves: the limits of four pure and eight
  good thirds, the mirror, the served keys, and the home-key rule on the `fourth` route.
  On stretched octaves only the share rules of §3.6 are proved.

### Routes on a uniform stretch of 1 cent per octave

Offsets in cents: fifths from 3/2, thirds from 5/4.

- `fifth`, `X` = mean third, from C: B–F♯ −8.75, F–C −7.71, other fifths 0. Thirds on D, A,
  E, B +10.75; on G♯, D♯, A♯, F +11.80; on C, G, F♯, C♯ +19.51.
- `fourth`, `X` = pure, from B♭: A–E −19.51, E–B +1.00, D♯–A♯ +2.05, other fifths 0. Thirds
  on C 0; on G, D, A +1.00; on E +20.51; on B, B♭, F +19.51; on F♯, C♯, G♯, D♯ +21.55.
- `octaves`, from C: B–F♯ −16.46, every other fifth 0. Thirds on D, A, E, B +3.05; the
  other eight +19.51.
- With the stretch set to 0, all three routes give the pure-octave values above.

## 9. Proof index

| Topic | File | Theorems |
|---|---|---|
| Circle model, bridges, gaps | `TuningLean/HybridMean.lean` | `pos`, `fifth_*`, `gaps_sum`, `mean_gaps`, `third_*`, `stretch_gaps` |
| Thirds budget and limits | `TuningLean/HybridMean.lean` | `thirds_sum`, `good_thirds_bound`, `at_most_eight`, `at_most_four`, `hm_eight` |
| Key rule, mirror, served keys | `TuningLean/HomeKey.lean` | `home_key`, `far_key`, `served_keys`, `narrow_iff`, `rotate_six`, `rotate_six_third`, `near_closer_iff`, `bridge_order` |
| Good thirds by bridge | `TuningLean/HomeKey.lean` | `good_count`, `eight_good_iff`, `four_good_of`, `third_gt` |
| Key change by a fifth | `TuningLean/HomeKey.lean` | `step_fifth`, `step_fifth_shortfall` |
| Routes, uniform stretch | `TuningLean/Routes.lean` | `Tuned`, `share`, `share_sum`, `Tuned.fifth_eq`, `Tuned.eq_pure`, `Tuned.third_eq`, `tuned_of_shares`, `fifth_route`, `fourth_route`, `fourth_route_thirds`, `Chained.gap`, `octaves_route` |
| Routes, any stretch | `TuningLean/Routes.lean` | `stretch`, `interval_up_octave`, `FifthRoute.*`, `FourthRoute.*`, `OctavesRoute.*` |
| Properties of the stretch | `TuningLean/Routes.lean` | `uniform_interval`, `monotone_interval`, `*.uniform`, `InRange`, `*.bounded`, `FifthRoute.eased`, `interval_up_octaves`, `interval_register_bound` |
| A range of inharmonicity | `TuningLean/Routes.lean` | `octStretch`, `octStretch_cStar`, `stretch_of_partial`, `inRange_of_inharmonicity`, `OctavesRoute.span` |
| Stretch shares | `TuningLean/Routes.lean` | `spread_realised`, `Tuned.bridge_eq`, `Tuned.gap_diff`, `Tuned.balanced_iff`, `fifth_route_balanced_iff`, `fourth_route_balanced_iff`, `octave_bridge_balanced_iff`, `in_octave_chain` |
| Half shares, bridge by ear | `TuningLean/Routes.lean` | `half_shares`, `half_balanced_iff`, `midpoint_bridge`, `FifthRoute.ear_gaps`, `FifthRoute.ear_balanced_iff`, `FifthRoute.ear_zone_iff` |
| Presets in small commas | `TuningLean/Routes.lean` | `FifthRoute.commas`, `FifthRoute.balanced_iff`, `FourthRoute.commas`, `FourthRoute.pure_iff`, `OctavesRoute.commas`, `OctavesRoute.pure_iff`, `OctavesRoute.synt_iff` |
| Preset zones | `TuningLean/Routes.lean` | `FifthRoute.zone_iff`, `FifthRoute.zone`, `FourthRoute.zone_iff`, `FourthRoute.zone`, `OctavesRoute.zone_iff`, `OctavesRoute.zone` |
| Stretched Helmholtz zone | `TuningLean/Routes.lean` | `OctavesRoute.bridge_thirds`, `OctavesRoute.zone`, `OctavesRoute.zone_iff`, `cHelm`, `cHelmUp`, `cHelm_bounds`, `cHelmUp_bounds`, `helm_zone_iff`, `OctavesRoute.goldilocks` |
| Stretched Helmholtz | `TuningLean/HybridMean.lean` | `helmX`, `helm_gaps`, `helm_thirds`, `helm_four` |
| Baroque Clavitone | `TuningLean/Baroque.lean` | `bq_gaps`, `bq_thirds`, `bq_four`, `bq_semitones`, `bq_kersting` |
| Romantic Meantone semitones | `TuningLean/Semitones.lean` | `rm_semitones`, `rm_S2`, `rm_kersting` |
| Chromatic order | `TuningLean/Kersting.lean` | `Irregular.kersting_three` and its converse |
| Two interval sizes | `TuningLean/Pairs.lean` | `TwoStep.pairs`, `Kersting.kersting_pairs` |
| Equal Pythagorean, chains | `TuningLean/TwoStep.lean`, `TuningLean/Chains.lean` | see `README.md` |
