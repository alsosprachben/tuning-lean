import Mathlib
import TuningLean.HomeKey
import TuningLean.Inharmonicity

/-!
# Routes between the chains, and the octave stretch

Two chains of rational fifths can be joined by more than one route. On pure octaves every
route gives the same notes, because a rational 4th is a 5th less an octave. On stretched
octaves it is a 5th less a *pure* octave, not less a stretched one, and the routes part.
This file works up from pure octaves in four levels.

**Level 0, pure octaves.** `Tuned.eq_pure`: every route gives the circle of
`HybridMean.lean`.

**Level 1, one stretched octave `o`.** A route is the data of `Tuned`: each chain link is
tuned as the rational interval `3/2 · 2^j` (`j = 0` a 5th, `j = -1` a 4th down, `j = 1` a
12th), the bridge as the third `X · 2^jb` (`jb = 0` a 3rd, `jb = 1` a 10th), and the circle
closes on seven octaves.

* `Tuned.fifth_eq`, `share_sum`: every fifth is its pure-octave size plus a whole number of
  octave stretches, its `share`, and the twelve shares add up to seven. A link takes `-j`,
  the near gap `2 - jb` plus the `j` of the three links under the bridge, and the far gap
  the rest.
* `Tuned.third_eq`: so each third moves by its four fifths' shares less two.
* `tuned_of_shares`: every such route is realised.
* `fifth_route`: the route of Romantic Meantone (the bridge, a 5th up, two octaves down) is
  the circle `fifth o X` of `HybridMean.lean`, with shares 2 and 5 on the gaps.
* `fourth_route`, `fourth_route_thirds`: the route of Baroque Clavitone (the bridge, an
  octave down, a rational 4th down) has shares 2 and 4 on the gaps and 1 on the link tuned
  as a 4th, whose 5th is one stretch wide. Only the bridge third itself is `X`: the other
  three near thirds are one stretch wider.
* `Chained.gap`, `octaves_route`: with no bridge, one chain of eleven rational 5ths (Stretched
  Helmholtz) puts all seven stretches on its one gap, and is the circle
  `fifth o (helmX o)`.

**Level 2, each octave its own stretch.** A keyboard is any `p : ℤ → ℝ` (pitch in octaves
by key number), and `stretch p n` is the stretch of the octave above key `n`.

* `interval_up_octave`: an interval moved up an octave changes by the difference of the
  stretches at its two ends.
* `sloped_interval`: with a stretch that rises steadily by `g` for each key, an interval
  of `w` keys widens by exactly `w g` for each octave it is moved up.
* `dev`, `dev_octave`, `dev_octaves`, `dev_mono`, `dev_range`, `dev_bend`, `dev_bends_up`,
  `dev_bends_down`, `dev_fifth`: the Railsback curve. How far a tuning stands above equal
  temperament along one note name is the running sum of the stretches. It rises all the way
  when every octave is stretched, bends upward where the stretch grows going up and downward
  where it grows going down, and a chain of 5ths of one size is a straight line.
* `twelve_fifths`, `comma_shared`, `fifths_of_octaves`: in any tuning the twelve 5ths on
  twelve neighbouring keys and the seven octaves on the lowest seven of them share the comma,
  so each octave's stretch comes off the 5ths. Tunings with the same octaves leave the same
  total to their 5ths, and differ only in where it falls.
* `stretch_fifth`, `stretch_fifths`, `seven_kinds`, `stretch_sum_fifths`, `some_octave_wide`,
  `wolf_octave`: on a keyboard where every 5th has one size there are seven kinds of octave,
  one for each chain of 5ths, and their stretches add up to `12 φ - 7`, the Pythagorean
  comma for pure 5ths. Some kind is stretched by at least a seventh of it, and six kinds
  stretched by no more than `s` leave the seventh stretched by at least the comma less
  `6 s`: matched octaves leave a wolf.
* `FifthRoute`, `FourthRoute`, `OctavesRoute`: the three routes as tuned on the keyboard.
  Each gap is its pure-octave size plus the stretches of the *particular* octaves the route
  crosses (`near_gap`, `far_gap`): the share of level 1 is the count of those octaves.

**Level 3, properties of the stretch.**

* `uniform_interval`: if every octave has the same stretch, intervals do not depend on the
  register, so the twelve-fifth circle of level 1 is well defined; and the route theorems
  give back its shares (`FifthRoute.uniform`, `FourthRoute.uniform`,
  `OctavesRoute.uniform`).
* `monotone_interval`: if the stretch never decreases up the keyboard, no interval narrows
  when moved up an octave.
* `InRange`, `FifthRoute.bounded`, `FourthRoute.bounded`, `OctavesRoute.bounded`: if the
  stretch lies between `a` and `b` for the octaves a route crosses, each gap lies between
  its sizes at the two uniform extremes `a` and `b`. Nothing is assumed about octaves
  outside that range, so notes there may misbehave without touching these claims. An
  interval that takes its octaves with both signs (the fourth route's third on G) can lie
  a further `b - a` outside the two extremes.
* `FifthRoute.eased`: within range, the stretch only eases the gaps, and no gap 5th is wider
  than pure.
* `interval_up_octaves`, `interval_register_bound`: an interval and its copy `m` octaves
  higher, both within the range, differ by at most `m (b - a)`.
* `octStretch`, `inRange_of_inharmonicity`: with octaves tuned to the 2nd partial, a range
  of inharmonicity coefficients on a set of keys is a range of stretch on those keys.
* `octStretch_cStar`, `OctavesRoute.span`: at the Equal Pythagorean coefficient each
  octave stretches by a seventh of the Pythagorean comma; and for coefficients between 0
  and `c*`, Stretched Helmholtz's one tempered 5th lies between the Pythagorean wolf and a
  rational 5th. That is the route's whole span, not a zone.

**Spreading the stretch.** The route decides where the seven stretches go, as a temperament
decides where a comma goes.

* `spread_realised`: every whole-number spread of seven stretches over the twelve fifths
  is tuned by some route. `Tuned.bridge_eq`: the bridge 3rd stays exactly `X` when the four
  fifths under it take two.
* `Tuned.gap_diff`, `Tuned.balanced_iff`: with the mean bridge, the two gap 5ths differ by
  a schisma less one stretch for each share the far gap has over the near gap.
  `fifth_route_balanced_iff`, `fourth_route_balanced_iff`, `octave_bridge_balanced_iff`:
  shares 2 and 5 balance at a third of a schisma, 2 and 4 at a half, 3 and 4 at a whole one.
* `half_shares`, `half_balanced_iff`: a bridge set halfway to a reference that lies `m`
  stretches flat gives the gaps `2 - m/2` and `5 + m/2`. `midpoint_bridge`,
  `FifthRoute.ear_gaps`, `FifthRoute.ear_balanced_iff`, `FifthRoute.ear_zone_iff`: this is
  Romantic Meantone as tuned by ear, with `m = 1`, which balances at a quarter of a schisma.
* `in_octave_chain`: one chain tuned inside a single octave puts one stretch on each of
  seven 5ths, where the three-octave route puts all seven on one.

**In small commas.** At the stretch of real strings each preset pays off a schisma, not a
Pythagorean comma.

* `FifthRoute.commas`, `FourthRoute.commas`, `OctavesRoute.commas`: each preset's tempered
  intervals as a syntonic comma or a schisma, less the stretches.
* `FifthRoute.balanced_iff`, `FourthRoute.pure_iff`, `OctavesRoute.pure_iff`: on a uniform
  stretch, Romantic Meantone's two gaps are equal at a third of a schisma per octave,
  Baroque Clavitone's schisma 5th is pure at a quarter, and Stretched Helmholtz's four 3rds
  are pure at a fifth.
* `FifthRoute.zone_iff`, `FourthRoute.zone_iff`, `OctavesRoute.zone_iff`: each of those
  intervals is closer than on pure octaves exactly from no stretch to twice that stretch:
  two thirds, a half, and two fifths of a schisma per octave. `FifthRoute.zone`,
  `FourthRoute.zone`, `OctavesRoute.zone` are the zones note by note.
* `OctavesRoute.bridge_thirds`, `OctavesRoute.zone`, `OctavesRoute.zone_iff`,
  `OctavesRoute.synt_iff`: the Stretched Helmholtz zone. For stretches between 0 and two
  fifths of a schisma the four 3rds are within a schisma of pure and the tempered 5th is a
  syntonic comma narrow to within two schismas.
* `cHelm`, `cHelmUp`, `cHelm_bounds`, `cHelmUp_bounds`, `helm_zone_iff`,
  `OctavesRoute.goldilocks`: the same zone in inharmonicity coefficients, 0 to about
  0.0003, centred on about 0.00015.
-/

open Real Finset

namespace TuningLean

namespace Routes

open HybridMean

/-! ## Level 1: one stretched octave -/

/-- A circle `f` of twelve fifths on the octave `o`, tuned by a route. Each of the ten chain
links is the rational interval `3/2 · 2^(j k)` once `j k` octaves are added to its fifth.
The bridge third from position 2 to position 6 is `X · 2^jb` once `jb` octaves are added.
The circle closes on seven octaves. -/
structure Tuned (o X : ℝ) (j : ℕ → ℤ) (jb : ℤ) (f : ℕ → ℝ) : Prop where
  link : ∀ k, k < 12 → k ≠ 5 → k ≠ 11 → f k + j k * o = P + j k
  bridge : f 2 + f 3 + f 4 + f 5 - 2 * o + jb * o = X + jb
  close : ∑ k ∈ range 12, f k = 7 * o

/-- The share of the circle's seven octave stretches that fifth `k` takes. -/
def share (j : ℕ → ℤ) (jb : ℤ) (k : ℕ) : ℤ :=
  if k = 5 then 2 - jb + j 2 + j 3 + j 4
  else if k = 11 then 5 + jb + j 0 + j 1 + j 6 + j 7 + j 8 + j 9 + j 10
  else -j k

/-- **The shares add up to seven**, whatever the route. -/
theorem share_sum (j : ℕ → ℤ) (jb : ℤ) : ∑ k ∈ range 12, share j jb k = 7 := by
  simp [Finset.sum_range_succ, share]
  ring

/-- **The share theorem.** On a stretched octave, each fifth of a route is its pure-octave
size plus its share of octave stretches. -/
theorem Tuned.fifth_eq {o X : ℝ} {j : ℕ → ℤ} {jb : ℤ} {f : ℕ → ℝ} (h : Tuned o X j jb f)
    {k : ℕ} (hk : k < 12) :
    f k = fifth 1 X k + share j jb k * (o - 1) := by
  have h0 := h.link 0 (by norm_num) (by norm_num) (by norm_num)
  have h1 := h.link 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.link 2 (by norm_num) (by norm_num) (by norm_num)
  have h3 := h.link 3 (by norm_num) (by norm_num) (by norm_num)
  have h4 := h.link 4 (by norm_num) (by norm_num) (by norm_num)
  have h6 := h.link 6 (by norm_num) (by norm_num) (by norm_num)
  have h7 := h.link 7 (by norm_num) (by norm_num) (by norm_num)
  have h8 := h.link 8 (by norm_num) (by norm_num) (by norm_num)
  have h9 := h.link 9 (by norm_num) (by norm_num) (by norm_num)
  have h10 := h.link 10 (by norm_num) (by norm_num) (by norm_num)
  have hb := h.bridge
  have hc := h.close
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hc
  by_cases h5 : k = 5
  · subst h5
    rw [fifth_gap1]
    simp only [share, ↓reduceIte]
    push_cast
    linear_combination hb - h2 - h3 - h4
  by_cases h11 : k = 11
  · subst h11
    rw [fifth_gap2]
    simp only [share, show (11 : ℕ) ≠ 5 by norm_num, ↓reduceIte]
    push_cast
    linear_combination hc - h0 - h1 - h6 - h7 - h8 - h9 - h10 - hb
  · rw [HybridMean.fifth_pure 1 X hk h5 h11]
    simp only [share, h5, h11, ↓reduceIte]
    push_cast
    linear_combination h.link k hk h5 h11

/-- **Level 0: on pure octaves the routes are one.** Every route gives the circle of
`HybridMean.lean`. -/
theorem Tuned.eq_pure {X : ℝ} {j : ℕ → ℤ} {jb : ℤ} {f : ℕ → ℝ} (h : Tuned 1 X j jb f)
    {k : ℕ} (hk : k < 12) : f k = fifth 1 X k := by
  rw [h.fifth_eq hk]; ring

/-- Each third moves by the shares of its four fifths, less the two octaves it folds. -/
theorem Tuned.third_eq {o X : ℝ} {j : ℕ → ℤ} {jb : ℤ} {f : ℕ → ℝ} (h : Tuned o X j jb f)
    (i : ℕ) :
    third f o i = third (fifth 1 X) 1 i +
      ((share j jb (i % 12) + share j jb ((i + 1) % 12) + share j jb ((i + 2) % 12) +
        share j jb ((i + 3) % 12) : ℤ) - 2) * (o - 1) := by
  unfold third
  rw [h.fifth_eq (Nat.mod_lt i (by norm_num)), h.fifth_eq (Nat.mod_lt (i + 1) (by norm_num)),
    h.fifth_eq (Nat.mod_lt (i + 2) (by norm_num)), h.fifth_eq (Nat.mod_lt (i + 3) (by norm_num))]
  push_cast
  ring

/-- **Every route is realised**: the pure-octave circle plus the shares is tuned by it. -/
theorem tuned_of_shares (o X : ℝ) (j : ℕ → ℤ) (jb : ℤ) :
    Tuned o X j jb (fun k => fifth 1 X k + share j jb k * (o - 1)) := by
  refine ⟨fun k hk h5 h11 => ?_, ?_, ?_⟩
  · simp only [HybridMean.fifth_pure 1 X hk h5 h11, share, h5, h11, ↓reduceIte]
    push_cast
    ring
  · simp only [HybridMean.fifth_pure 1 X (show 2 < 12 by norm_num) (by norm_num) (by norm_num),
      HybridMean.fifth_pure 1 X (show 3 < 12 by norm_num) (by norm_num) (by norm_num),
      HybridMean.fifth_pure 1 X (show 4 < 12 by norm_num) (by norm_num) (by norm_num),
      fifth_gap1, share,
      show (2 : ℕ) ≠ 5 by norm_num, show (3 : ℕ) ≠ 5 by norm_num, show (4 : ℕ) ≠ 5 by norm_num,
      show (2 : ℕ) ≠ 11 by norm_num, show (3 : ℕ) ≠ 11 by norm_num,
      show (4 : ℕ) ≠ 11 by norm_num, ↓reduceIte]
    push_cast
    ring
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, share_sum, fifth_sum]
    push_cast
    ring

/-- **The fifth route** (Romantic Meantone: the bridge, a 5th up, two octaves down) is the
circle of `HybridMean.lean`: every link a rational 5th and the bridge a plain third. Its gaps
take two and five of the seven stretches (`HybridMean.stretch_gaps`). -/
theorem fifth_route (o X : ℝ) : Tuned o X (fun _ => 0) 0 (fifth o X) := by
  refine ⟨fun k hk h5 h11 => ?_, ?_, fifth_sum o X⟩
  · rw [HybridMean.fifth_pure o X hk h5 h11]; simp
  · rw [HybridMean.fifth_pure o X (show 2 < 12 by norm_num) (by norm_num) (by norm_num),
      HybridMean.fifth_pure o X (show 3 < 12 by norm_num) (by norm_num) (by norm_num),
      HybridMean.fifth_pure o X (show 4 < 12 by norm_num) (by norm_num) (by norm_num), fifth_gap1]
    push_cast
    ring

/-- The fourth route's links: rational 5ths, except position 6 to 7 (E–B in Baroque
Clavitone), which is tuned as a rational 4th down. -/
def fourthLinks (k : ℕ) : ℤ := if k = 6 then -1 else 0

/-- **The fourth route** (Baroque Clavitone: the bridge, an octave down, a rational 4th
down). The link tuned as a 4th takes one stretch, so its 5th is one stretch wide; the near
gap takes two and the far gap four. -/
theorem fourth_route {o X : ℝ} {f : ℕ → ℝ} (h : Tuned o X fourthLinks 0 f) :
    (∀ k, k < 12 → k ≠ 5 → k ≠ 6 → k ≠ 11 → f k = P) ∧
    f 6 = P + (o - 1) ∧
    f 5 = fifth 1 X 5 + 2 * (o - 1) ∧
    f 11 = fifth 1 X 11 + 4 * (o - 1) := by
  refine ⟨fun k hk h5 h6 h11 => ?_, ?_, ?_, ?_⟩
  · rw [h.fifth_eq hk, HybridMean.fifth_pure 1 X hk h5 h11]
    simp [share, fourthLinks, h5, h6, h11]
  · rw [h.fifth_eq (by norm_num),
      HybridMean.fifth_pure 1 X (by norm_num) (by norm_num) (by norm_num)]
    simp [share, fourthLinks]
  · rw [h.fifth_eq (by norm_num)]
    simp [share, fourthLinks]
  · rw [h.fifth_eq (by norm_num)]
    simp [share, fourthLinks]

/-- **The fourth route's thirds.** Only the bridge third itself is `X`. The other three near
thirds, which cross the link tuned as a 4th, are one stretch wider, and the four far thirds
are two stretches wider than on pure octaves. -/
theorem fourth_route_thirds {o X : ℝ} {f : ℕ → ℝ} (h : Tuned o X fourthLinks 0 f) :
    third f o 2 = X ∧
    (∀ i, (i = 3 ∨ i = 4 ∨ i = 5) → third f o i = X + (o - 1)) ∧
    (∀ i, (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      third f o i = 3 - 4 * P - X + 2 * (o - 1)) := by
  have k2 : (share fourthLinks 0 (2 % 12) + share fourthLinks 0 ((2 + 1) % 12) +
      share fourthLinks 0 ((2 + 2) % 12) + share fourthLinks 0 ((2 + 3) % 12) : ℤ) = 2 := by
    decide
  have kn : ∀ i, (i = 3 ∨ i = 4 ∨ i = 5) →
      (share fourthLinks 0 (i % 12) + share fourthLinks 0 ((i + 1) % 12) +
        share fourthLinks 0 ((i + 2) % 12) + share fourthLinks 0 ((i + 3) % 12) : ℤ) = 3 := by
    rintro i (rfl | rfl | rfl) <;> decide
  have kf : ∀ i, (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      (share fourthLinks 0 (i % 12) + share fourthLinks 0 ((i + 1) % 12) +
        share fourthLinks 0 ((i + 2) % 12) + share fourthLinks 0 ((i + 3) % 12) : ℤ) = 4 := by
    rintro i (rfl | rfl | rfl | rfl) <;> decide
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [h.third_eq, third_bridge 1 X (by norm_num), k2]
    push_cast
    ring
  · rw [h.third_eq, third_bridge 1 X (by omega), kn i hi]
    push_cast
    ring
  · rw [h.third_eq, third_gap2 1 X hi, kf i hi]
    push_cast
    ring

/-- A single chain of eleven links with no bridge: every fifth but the one at position 5 is
tuned, and the circle closes on seven octaves. -/
structure Chained (o : ℝ) (j : ℕ → ℤ) (f : ℕ → ℝ) : Prop where
  link : ∀ k, k < 12 → k ≠ 5 → f k + j k * o = P + j k
  close : ∑ k ∈ range 12, f k = 7 * o

/-- **One chain puts everything on its gap**: the Pythagorean comma less seven stretches,
less one more for each octave folded into a link. -/
theorem Chained.gap {o : ℝ} {j : ℕ → ℤ} {f : ℕ → ℝ} (h : Chained o j f) :
    f 5 = (7 - 11 * P) +
      (7 + j 0 + j 1 + j 2 + j 3 + j 4 + j 6 + j 7 + j 8 + j 9 + j 10 + j 11 : ℤ) * (o - 1) := by
  have h0 := h.link 0 (by norm_num) (by norm_num)
  have h1 := h.link 1 (by norm_num) (by norm_num)
  have h2 := h.link 2 (by norm_num) (by norm_num)
  have h3 := h.link 3 (by norm_num) (by norm_num)
  have h4 := h.link 4 (by norm_num) (by norm_num)
  have h6 := h.link 6 (by norm_num) (by norm_num)
  have h7 := h.link 7 (by norm_num) (by norm_num)
  have h8 := h.link 8 (by norm_num) (by norm_num)
  have h9 := h.link 9 (by norm_num) (by norm_num)
  have h10 := h.link 10 (by norm_num) (by norm_num)
  have h11 := h.link 11 (by norm_num) (by norm_num)
  have hc := h.close
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hc
  push_cast
  linear_combination hc - h0 - h1 - h2 - h3 - h4 - h6 - h7 - h8 - h9 - h10 - h11

/-- **The octaves route** (Stretched Helmholtz: eleven rational 5ths, folded by octaves) is
the circle of `HybridMean.lean` on the schismatic bridge `helmX o`, which moves with the
octave. Its one gap takes all seven stretches. -/
theorem octaves_route {o : ℝ} {f : ℕ → ℝ} (h : Chained o (fun _ => 0) f) {k : ℕ}
    (hk : k < 12) : f k = fifth o (helmX o) k := by
  by_cases h5 : k = 5
  · subst h5
    rw [h.gap, fifth_gap1]
    unfold helmX
    push_cast
    ring
  have hl := h.link k hk h5
  simp only [Int.cast_zero, zero_mul, add_zero] at hl
  by_cases h11 : k = 11
  · subst h11
    rw [hl, (helm_gaps o).1]
  · rw [hl, HybridMean.fifth_pure o _ hk h5 h11]

/-! ## Spreading the stretch

Twelve fifths span seven octaves, so seven stretches land among the twelve fifths. The route
decides where, as a temperament decides where a comma goes. -/

/-- The bridge 3rd, inside the octave, is `X` less one stretch for each octave the bridge
is tuned across. With the bridge tuned inside the octave (`jb = 0`) it is exactly `X`, and
its four fifths take exactly two stretches. -/
theorem Tuned.bridge_eq {o X : ℝ} {j : ℕ → ℤ} {jb : ℤ} {f : ℕ → ℝ} (h : Tuned o X j jb f) :
    f 2 + f 3 + f 4 + f 5 - 2 * o = X - jb * (o - 1) := by
  linear_combination h.bridge

/-- **Every spread of the seven stretches is a route.** For any whole numbers `s k` on the
twelve fifths that add up to seven, some route tunes each fifth to its pure-octave size plus
`s k` stretches. Its links are tuned as `3/2 · 2^(-s k)`, and its bridge across
`2 - (s 2 + s 3 + s 4 + s 5)` octaves: inside the octave exactly when the four fifths under
the bridge take two stretches. -/
theorem spread_realised (o X : ℝ) (s : ℕ → ℤ) (hs : ∑ k ∈ range 12, s k = 7) :
    ∃ (j : ℕ → ℤ) (jb : ℤ) (f : ℕ → ℝ), Tuned o X j jb f ∧
      jb = 2 - (s 2 + s 3 + s 4 + s 5) ∧ ∀ k, k < 12 → f k = fifth 1 X k + s k * (o - 1) := by
  refine ⟨fun k => -s k, 2 - (s 2 + s 3 + s 4 + s 5), _, tuned_of_shares o X _ _, rfl, ?_⟩
  intro k _
  have hsh : share (fun k => -s k) (2 - (s 2 + s 3 + s 4 + s 5)) k = s k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    unfold share
    split_ifs with h5 h11
    · subst h5; ring
    · subst h11; linarith
    · ring
  simp only [hsh]

/-- **The route sets the balance.** With the mean bridge, the two gap 5ths of any route
differ by a schisma less one stretch for each share the far gap has over the near gap. -/
theorem Tuned.gap_diff {o : ℝ} {j : ℕ → ℤ} {jb : ℤ} {f : ℕ → ℝ} (h : Tuned o mean3 j jb f) :
    f 5 - f 11 = schisma - ((share j jb 11 - share j jb 5 : ℤ) : ℝ) * (o - 1) := by
  rw [h.fifth_eq (show 5 < 12 by norm_num), h.fifth_eq (show 11 < 12 by norm_num),
    fifth_gap1, fifth_gap2, mean3_eq]
  unfold schisma pyth synt
  push_cast
  ring

/-- The two gap 5ths are equal exactly when those extra shares make up the schisma. -/
theorem Tuned.balanced_iff {o : ℝ} {j : ℕ → ℤ} {jb : ℤ} {f : ℕ → ℝ}
    (h : Tuned o mean3 j jb f) :
    f 5 = f 11 ↔ ((share j jb 11 - share j jb 5 : ℤ) : ℝ) * (o - 1) = schisma := by
  have := h.gap_diff
  constructor <;> intro h' <;> linarith

/-- The fifth route with the mean bridge (shares 2 and 5) balances at a third of a
schisma. -/
theorem fifth_route_balanced_iff (o : ℝ) :
    fifth o mean3 5 = fifth o mean3 11 ↔ o - 1 = schisma / 3 := by
  have h5 : share (fun _ => 0) 0 5 = 2 := by decide
  have h11 : share (fun _ => 0) 0 11 = 5 := by decide
  rw [(fifth_route o mean3).balanced_iff, h11, h5]
  push_cast
  constructor <;> intro h' <;> linarith

/-- The fourth route with the mean bridge (shares 2 and 4, and 1 on the link tuned as a
4th) balances at half a schisma. -/
theorem fourth_route_balanced_iff {o : ℝ} {f : ℕ → ℝ} (h : Tuned o mean3 fourthLinks 0 f) :
    f 5 = f 11 ↔ o - 1 = schisma / 2 := by
  have h5 : share fourthLinks 0 5 = 2 := by decide
  have h11 : share fourthLinks 0 11 = 4 := by decide
  rw [h.balanced_iff, h11, h5]
  push_cast
  constructor <;> intro h' <;> linarith

/-- With the mean bridge tuned an octave down (shares 3 and 4), the gaps balance at a whole
schisma, and the bridge 3rd inside the octave is one stretch wider than the mean 3rd. -/
theorem octave_bridge_balanced_iff {o : ℝ} {f : ℕ → ℝ}
    (h : Tuned o mean3 (fun _ => 0) (-1) f) :
    (f 5 = f 11 ↔ o - 1 = schisma) ∧ f 2 + f 3 + f 4 + f 5 - 2 * o = mean3 + (o - 1) := by
  have h5 : share (fun _ => 0) (-1) 5 = 3 := by decide
  have h11 : share (fun _ => 0) (-1) 11 = 4 := by decide
  refine ⟨?_, ?_⟩
  · rw [h.balanced_iff, h11, h5]
    push_cast
    constructor <;> intro h' <;> linarith
  · rw [h.bridge_eq]
    push_cast
    ring

/-- **A midpoint reference gives half shares.** Set the bridge halfway between the pure 3rd
and a Pythagorean reference that is reached through `m` stretched octaves, and so lies `m`
stretches flat. The bridge is then the mean 3rd less `m / 2` stretches, and on the fifth
route the gaps take `2 - m / 2` and `5 + m / 2`. -/
theorem half_shares (o : ℝ) (m : ℤ) :
    fifth o (mean3 - m * (o - 1) / 2) 5 = fifth 1 mean3 5 + (2 - (m : ℝ) / 2) * (o - 1) ∧
    fifth o (mean3 - m * (o - 1) / 2) 11 =
      fifth 1 mean3 11 + (5 + (m : ℝ) / 2) * (o - 1) := by
  simp only [fifth_gap1, fifth_gap2]
  constructor <;> ring

/-- With that bridge the two gap 5ths are equal exactly when `3 + m` stretches make up the
schisma. -/
theorem half_balanced_iff (o : ℝ) (m : ℤ) :
    fifth o (mean3 - m * (o - 1) / 2) 5 = fifth o (mean3 - m * (o - 1) / 2) 11 ↔
      (3 + (m : ℝ)) * (o - 1) = schisma := by
  rw [fifth_gap1, fifth_gap2, mean3_eq]
  unfold schisma pyth synt
  constructor
  · intro h; linear_combination (-1 : ℝ) * h
  · intro h; linear_combination (-1 : ℝ) * h

/-- The links of one chain tuned inside a single octave from F♯: a rational 4th down at
positions 0, 2, 4, 7, 9, 11, and a rational 5th up at the other five. -/
def inOctaveLinks (k : ℕ) : ℤ :=
  if k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 7 ∨ k = 9 ∨ k = 11 then -1 else 0

/-- **One chain tuned inside an octave spreads the stretch evenly.** Where the three-octave
route puts all seven stretches on the one tempered 5th, the same chain tuned by 5ths up and
4ths down inside one octave puts one stretch on each of seven 5ths, at positions 0, 2, 4,
5, 7, 9, 11 of the circle, and leaves the other five rational. -/
theorem in_octave_chain {o : ℝ} {f : ℕ → ℝ} (h : Chained o inOctaveLinks f) :
    f 5 = (7 - 11 * P) + (o - 1) ∧
    (∀ k, (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 7 ∨ k = 9 ∨ k = 11) → f k = P + (o - 1)) ∧
    (∀ k, (k = 1 ∨ k = 3 ∨ k = 6 ∨ k = 8 ∨ k = 10) → f k = P) := by
  refine ⟨?_, ?_, ?_⟩
  · have hs : (7 + inOctaveLinks 0 + inOctaveLinks 1 + inOctaveLinks 2 + inOctaveLinks 3 +
        inOctaveLinks 4 + inOctaveLinks 6 + inOctaveLinks 7 + inOctaveLinks 8 +
        inOctaveLinks 9 + inOctaveLinks 10 + inOctaveLinks 11 : ℤ) = 1 := by decide
    rw [h.gap, hs]
    push_cast
    ring
  · intro k hk
    have hl := h.link k (by omega) (by omega)
    have hj : inOctaveLinks k = -1 := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hj] at hl
    push_cast at hl
    linarith
  · intro k hk
    have hl := h.link k (by omega) (by omega)
    have hj : inOctaveLinks k = 0 := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hj] at hl
    push_cast at hl
    linarith

/-! ## Level 2: each octave its own stretch -/

/-- The stretch of the octave above key `n`, on a keyboard with pitches `p` in octaves. -/
noncomputable def stretch (p : ℤ → ℝ) (n : ℤ) : ℝ := p (n + 12) - p n - 1

/-- An octave is one pure octave and its stretch. -/
lemma octave_eq (p : ℤ → ℝ) (n : ℤ) : p (n + 12) = p n + 1 + stretch p n := by
  unfold stretch; ring

/-- **An interval moved up an octave** changes by the difference of the stretches at its
two ends. -/
theorem interval_up_octave (p : ℤ → ℝ) (n w : ℤ) :
    p (n + 12 + w) - p (n + 12) = p (n + w) - p n + (stretch p (n + w) - stretch p n) := by
  unfold stretch
  rw [show n + w + 12 = n + 12 + w by ring]
  ring

/-! ## Level 3: properties of the stretch -/

/-- **Uniform stretch makes intervals register-free.** If every octave has the same stretch,
an interval is the same in every octave, so the circle of twelve fifths is well defined. -/
theorem uniform_interval {p : ℤ → ℝ} {σ : ℝ} (h : ∀ n, stretch p n = σ) (n w : ℤ) :
    p (n + 12 + w) - p (n + 12) = p (n + w) - p n := by
  rw [interval_up_octave, h, h]; ring

/-- **Rising stretch widens intervals upward.** If the stretch never decreases up the
keyboard, no interval narrows when moved up an octave. -/
theorem monotone_interval {p : ℤ → ℝ} (h : Monotone (stretch p)) (n : ℤ) {w : ℤ}
    (hw : 0 ≤ w) : p (n + w) - p n ≤ p (n + 12 + w) - p (n + 12) := by
  rw [interval_up_octave]
  have := h (show n ≤ n + w by omega)
  linarith

/-- The octaves above keys `lo` through `hi` all have a stretch between `a` and `b`. Nothing
is assumed about any other octave. -/
def InRange (p : ℤ → ℝ) (a b : ℝ) (lo hi : ℤ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → a ≤ stretch p n ∧ stretch p n ≤ b

/-- An interval moved up `m` octaves changes by the differences of the stretches at its two
ends, octave by octave. -/
theorem interval_up_octaves (p : ℤ → ℝ) (n w : ℤ) (m : ℕ) :
    p (n + 12 * m + w) - p (n + 12 * m) = p (n + w) - p n +
      ∑ i ∈ range m, (stretch p (n + w + 12 * i) - stretch p (n + 12 * i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h := interval_up_octave p (n + 12 * m) w
    rw [show n + 12 * ((m + 1 : ℕ) : ℤ) + w = n + 12 * m + 12 + w by push_cast; ring,
      show n + 12 * ((m + 1 : ℕ) : ℤ) = n + 12 * m + 12 by push_cast; ring, h,
      show n + 12 * (m : ℤ) + w = n + w + 12 * m by ring]

/-- **Within the range, an interval keeps its size to within the width of the range per
octave.** If the stretch lies between `a` and `b` for the octaves above keys `lo` to `hi`,
an interval and its copy `m` octaves higher, both inside the notes those octaves span,
differ by at most `m (b - a)`. -/
theorem interval_register_bound {p : ℤ → ℝ} {a b : ℝ} {lo hi : ℤ} (hb : InRange p a b lo hi)
    {n w : ℤ} (m : ℕ) (hn : lo ≤ n) (hw : 0 ≤ w) (hm : n + w + 12 * m ≤ hi + 12) :
    |(p (n + 12 * m + w) - p (n + 12 * m)) - (p (n + w) - p n)| ≤ m * (b - a) := by
  rw [interval_up_octaves, add_sub_cancel_left]
  calc |∑ i ∈ range m, (stretch p (n + w + 12 * i) - stretch p (n + 12 * i))|
      ≤ ∑ i ∈ range m, |stretch p (n + w + 12 * i) - stretch p (n + 12 * i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range m, (b - a) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i < m := Finset.mem_range.1 hi
        have h1 := hb (n + w + 12 * i) (by omega) (by omega)
        have h2 := hb (n + 12 * i) (by omega) (by omega)
        rw [abs_sub_le_iff]
        constructor <;> linarith
    _ = m * (b - a) := by simp; ring

/-- **A steady slope skews exactly.** If the stretch rises by `g` for each key up the
keyboard, an interval of `w` keys widens by exactly `w g` for each octave it is moved up.
So the skew is systematic, and it grows with the width of the interval: a 5th skews
`7/4` as fast as a major 3rd. -/
theorem sloped_interval {p : ℤ → ℝ} {s g : ℝ} (h : ∀ n : ℤ, stretch p n = s + g * n)
    (n w : ℤ) (m : ℕ) :
    p (n + 12 * m + w) - p (n + 12 * m) = p (n + w) - p n + m * (w * g) := by
  have hsum : ∀ i ∈ range m, stretch p (n + w + 12 * i) - stretch p (n + 12 * i) = w * g := by
    intro i _
    rw [h, h]
    push_cast
    ring
  rw [interval_up_octaves, Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

/-! ## The Railsback curve

Railsback measured how far tuned pianos stand from equal temperament across the keyboard:
flat in the bass, sharp in the treble, in the shape of an S. These statements give that
shape from the stretches alone, for any tuning on any strings. -/

/-- How far a tuning stands above equal temperament at key `n`, in octaves. Equal
temperament puts key `n` at `n / 12`. -/
noncomputable def dev (p : ℤ → ℝ) (n : ℤ) : ℝ := p n - n / 12

/-- **Each octave up adds its own stretch.** -/
theorem dev_octave (p : ℤ → ℝ) (n : ℤ) : dev p (n + 12) - dev p n = stretch p n := by
  unfold dev stretch
  push_cast
  ring

/-- **The Railsback curve is the running sum of the stretches.** Along one note name, the
tuning stands above equal temperament by what it did at the start, plus the stretch of
every octave between. -/
theorem dev_octaves (p : ℤ → ℝ) (n : ℤ) (m : ℕ) :
    dev p (n + 12 * m) = dev p n + ∑ i ∈ range m, stretch p (n + 12 * i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h := dev_octave p (n + 12 * m)
    rw [show n + 12 * ((m + 1 : ℕ) : ℤ) = n + 12 * m + 12 by push_cast; ring]
    linarith

/-- **It rises all the way up when every octave is stretched**: flat in the bass and sharp
in the treble, against any key between. -/
theorem dev_mono {p : ℤ → ℝ} (h : ∀ k, 0 ≤ stretch p k) (n : ℤ) (m : ℕ) :
    dev p n ≤ dev p (n + 12 * m) := by
  rw [dev_octaves]
  have h0 : 0 ≤ ∑ i ∈ range m, stretch p (n + 12 * i) := Finset.sum_nonneg fun i _ => h _
  linarith

/-- **The bend of the curve is the change of the stretch** from one octave to the next. -/
theorem dev_bend (p : ℤ → ℝ) (n : ℤ) :
    dev p (n + 24) - 2 * dev p (n + 12) + dev p n = stretch p (n + 12) - stretch p n := by
  have h1 := dev_octave p n
  have h2 := dev_octave p (n + 12)
  rw [show n + 12 + 12 = n + 24 by ring] at h2
  linarith

/-- So the curve bends upward wherever the stretch grows going up, as in the treble. -/
theorem dev_bends_up {p : ℤ → ℝ} {n : ℤ} (h : stretch p n ≤ stretch p (n + 12)) :
    2 * dev p (n + 12) ≤ dev p (n + 24) + dev p n := by
  have := dev_bend p n
  linarith

/-- And it bends downward wherever the stretch grows going down, as in the bass. With
strings stiffest at the two ends of the keyboard, that is the S of Railsback's curve. -/
theorem dev_bends_down {p : ℤ → ℝ} {n : ℤ} (h : stretch p (n + 12) ≤ stretch p n) :
    dev p (n + 24) + dev p n ≤ 2 * dev p (n + 12) := by
  have := dev_bend p n
  linarith

/-- **A chain of 5ths of one size is a straight line against equal temperament.** Each 5th
of size `φ` adds the same `φ - 7/12`, wherever it is on the keyboard and whatever the
strings. -/
theorem dev_fifth {p : ℤ → ℝ} {φ : ℝ} {n : ℤ} (h : p (n + 7) - p n = φ) :
    dev p (n + 7) - dev p n = φ - 7 / 12 := by
  unfold dev
  push_cast
  linarith

/-- **Within a range, the curve rises between two limits.** If the octaves above keys `lo`
through `hi` each stretch by between `a` and `b`, the tuning rises above equal temperament
by between `m a` and `m b` over `m` of those octaves. Nothing is assumed about the shape of
the stretch inside the range, or about any other octave. -/
theorem dev_range {p : ℤ → ℝ} {a b : ℝ} {lo hi : ℤ} (hb : InRange p a b lo hi) {n : ℤ}
    (m : ℕ) (hn : lo ≤ n) (hm : n + 12 * m ≤ hi + 12) :
    m * a ≤ dev p (n + 12 * m) - dev p n ∧ dev p (n + 12 * m) - dev p n ≤ m * b := by
  rw [dev_octaves, add_sub_cancel_left]
  constructor
  · calc (m : ℝ) * a = ∑ _i ∈ range m, a := by simp
      _ ≤ ∑ i ∈ range m, stretch p (n + 12 * i) :=
        Finset.sum_le_sum fun i hi =>
          (hb (n + 12 * i) (by omega) (by have := Finset.mem_range.1 hi; omega)).1
  · calc ∑ i ∈ range m, stretch p (n + 12 * i) ≤ ∑ _i ∈ range m, b :=
        Finset.sum_le_sum fun i hi =>
          (hb (n + 12 * i) (by omega) (by have := Finset.mem_range.1 hi; omega)).2
      _ = m * b := by simp

/-! ## The 5ths and the octaves share the comma

On any keyboard, whatever the tuning: what the 5ths do not take of the comma, the octaves
do. This is the trade between the 5th and the octave. -/

/-- **Twelve 5ths are seven octaves.** The twelve 5ths on twelve neighbouring keys add up to
the seven octaves on the lowest seven of those keys. -/
theorem twelve_fifths (p : ℤ → ℝ) (n : ℤ) :
    ∑ i ∈ range 12, (p (n + i + 7) - p (n + i)) = 7 + ∑ k ∈ range 7, stretch p (n + k) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, stretch]
  push_cast
  ring_nf

/-- **The 5ths and the octaves share the comma.** Measured from any size `φ` of 5th: how far
the twelve 5ths on twelve neighbouring keys fall short of `φ`, and how far the seven octaves
on the lowest seven of those keys are stretched, add up to `12 φ - 7`. For the pure 5th
that is the Pythagorean comma. So each octave's stretch comes off the 5ths, and a mean
stretch of `s` on the seven octaves takes `7 s / 12` off the mean 5th. -/
theorem comma_shared (p : ℤ → ℝ) (φ : ℝ) (n : ℤ) :
    ∑ i ∈ range 12, (φ - (p (n + i + 7) - p (n + i))) + ∑ k ∈ range 7, stretch p (n + k) =
      12 * φ - 7 := by
  rw [Finset.sum_sub_distrib, twelve_fifths]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The octaves fix the 5ths' share, and the tuning decides only where it falls.** Two
tunings whose octaves on seven neighbouring keys are stretched alike have 5ths on the twelve
keys from the lowest of them that add up alike. On a piano with every octave matched to its
strings, every tuning leaves the same total to its 5ths. -/
theorem fifths_of_octaves {p q : ℤ → ℝ} {n : ℤ}
    (h : ∀ k ∈ range 7, stretch p (n + k) = stretch q (n + k)) :
    ∑ i ∈ range 12, (p (n + i + 7) - p (n + i)) = ∑ i ∈ range 12, (q (n + i + 7) - q (n + i)) := by
  rw [twelve_fifths, twelve_fifths, Finset.sum_congr rfl h]

/-! ## Pure 5ths: the octaves share the comma

On a keyboard where every 5th has one size, nothing is left to choose about the octaves but
where their stretch goes. -/

/-- **With every 5th of one size, the octave seven keys up is stretched exactly as much.** -/
theorem stretch_fifth {p : ℤ → ℝ} {φ : ℝ} (h : ∀ n, p (n + 7) - p n = φ) (n : ℤ) :
    stretch p (n + 7) = stretch p n := by
  unfold stretch
  have h1 := h n
  have h2 := h (n + 12)
  rw [show n + 7 + 12 = n + 12 + 7 by ring]
  linarith

/-- And so is the octave any number of 5ths away, up or down. -/
theorem stretch_fifths {p : ℤ → ℝ} {φ : ℝ} (h : ∀ n, p (n + 7) - p n = φ) (n j : ℤ) :
    stretch p (n + 7 * j) = stretch p n := by
  refine Int.induction_on j (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · rw [show n + 7 * ((i : ℤ) + 1) = n + 7 * i + 7 by ring, stretch_fifth h, ih]
  · have h7 := stretch_fifth h (n + 7 * (-(i : ℤ) - 1))
    rw [show n + 7 * (-(i : ℤ) - 1) + 7 = n + 7 * (-(i : ℤ)) by ring] at h7
    rw [← h7, ih]

/-- **There are seven kinds of octave**, one for each chain of 5ths: every octave on the
keyboard is stretched exactly as much as one of seven octaves stacked from any key `n`.
Seven stacked octaves pass through all seven chains, because 12 and 7 share no factor. -/
theorem seven_kinds {p : ℤ → ℝ} {φ : ℝ} (h : ∀ n, p (n + 7) - p n = φ) (n m : ℤ) :
    ∃ k ∈ range 7, stretch p m = stretch p (n + 12 * k) := by
  obtain ⟨k, hk, j, hj⟩ : ∃ k : ℕ, k < 7 ∧ ∃ j : ℤ, m = n + 12 * k + 7 * j := by
    refine ⟨((3 * (m - n)) % 7).toNat, by omega, (m - n - 12 * ((3 * (m - n)) % 7)) / 7, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact ⟨k, Finset.mem_range.2 hk, by rw [hj, stretch_fifths h]⟩

/-- **The seven kinds of octave share the comma.** With every 5th of size `φ`, the stretches
of seven octaves stacked from any key add up to `12 φ - 7`: for pure 5ths, the Pythagorean
comma. No choice of octaves makes the total smaller. -/
theorem stretch_sum_fifths {p : ℤ → ℝ} {φ : ℝ} (h : ∀ n, p (n + 7) - p n = φ) (n : ℤ) :
    ∑ k ∈ range 7, stretch p (n + 12 * k) = 12 * φ - 7 := by
  have h5 : ∀ j : ℕ, p (n + 7 * j) = p n + j * φ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := h (n + 7 * j)
      rw [show n + 7 * ((j + 1 : ℕ) : ℤ) = n + 7 * j + 7 by push_cast; ring]
      push_cast
      linarith
  have h12 := h5 12
  have hd := dev_octaves p n 7
  unfold dev at hd
  norm_num at h12 hd
  linarith

/-- So some kind of octave is stretched by at least a seventh of the comma. Equal
Pythagorean Temperament gives every kind exactly that. -/
theorem some_octave_wide {p : ℤ → ℝ} {φ : ℝ} (h : ∀ n, p (n + 7) - p n = φ) (n : ℤ) :
    ∃ k ∈ range 7, (12 * φ - 7) / 7 ≤ stretch p (n + 12 * k) := by
  refine Finset.exists_le_of_sum_le ⟨0, by simp⟩ ?_
  rw [stretch_sum_fifths h n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

/-- **Matched octaves leave a wolf.** With every 5th of size `φ`, if six of the seven kinds
of octave are each stretched by no more than `s`, the seventh is stretched by at least
`12 φ - 7 - 6 s`: the whole comma, less what the six took. -/
theorem wolf_octave {p : ℤ → ℝ} {φ s : ℝ} (h : ∀ n, p (n + 7) - p n = φ) (n : ℤ) {k₀ : ℕ}
    (hk : k₀ ∈ range 7) (hs : ∀ k ∈ range 7, k ≠ k₀ → stretch p (n + 12 * k) ≤ s) :
    12 * φ - 7 - 6 * s ≤ stretch p (n + 12 * k₀) := by
  have hsum := stretch_sum_fifths h n
  rw [← Finset.add_sum_erase _ _ hk] at hsum
  have hle : ∑ k ∈ (range 7).erase k₀, stretch p (n + 12 * k) ≤ 6 * s := by
    calc ∑ k ∈ (range 7).erase k₀, stretch p (n + 12 * k)
        ≤ ∑ _k ∈ (range 7).erase k₀, s :=
          Finset.sum_le_sum fun k hk' =>
            hs k (Finset.mem_of_mem_erase hk') (Finset.ne_of_mem_erase hk')
      _ = 6 * s := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range, nsmul_eq_mul]
          norm_num
  linarith

/-! ## The three routes on the keyboard

Key numbers are MIDI numbers: C3 is 48, C4 is 60, A4 is 69. The octaves a route folds through
are whatever the instrument gives; `stretch` names their sizes. -/

/-- **The fifth route, as tuned from C3** (Romantic Meantone on a piano). Chain one C3 G3 D4
A4 E5 B5; the bridge D4–F♯4; a 5th up to C♯5; two octaves down to C♯3; chain two C♯3 G♯3 D♯4
A♯4 F5. -/
structure FifthRoute (X : ℝ) (p : ℤ → ℝ) : Prop where
  g3 : p 55 - p 48 = P
  d4 : p 62 - p 55 = P
  a4 : p 69 - p 62 = P
  e5 : p 76 - p 69 = P
  b5 : p 83 - p 76 = P
  bridge : p 66 - p 62 = X
  cs5 : p 73 - p 66 = P
  gs3 : p 56 - p 49 = P
  ds4 : p 63 - p 56 = P
  as4 : p 70 - p 63 = P
  f5 : p 77 - p 70 = P

/-- The near gap B3–F♯4 is eased by the two octaves B3–B4 and B4–B5. -/
theorem FifthRoute.near_gap {X : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p) :
    p 66 - p 59 = (X + 2 - 3 * P) + stretch p 59 + stretch p 71 := by
  have e1 := octave_eq p 59
  have e2 := octave_eq p 71
  norm_num at e1 e2
  linarith [h.a4, h.e5, h.b5, h.bridge]

/-- The far gap F4–C5 is eased by five octaves: C3–C4, C4–C5, C♯3–C♯4, C♯4–C♯5, F4–F5. -/
theorem FifthRoute.far_gap {X : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p) :
    p 72 - p 65 = (5 - 7 * P - X) + stretch p 48 + stretch p 60 + stretch p 49 +
      stretch p 61 + stretch p 65 := by
  have e1 := octave_eq p 48
  have e2 := octave_eq p 60
  have e3 := octave_eq p 49
  have e4 := octave_eq p 61
  have e5 := octave_eq p 65
  norm_num at e1 e2 e3 e4 e5
  linarith [h.g3, h.d4, h.bridge, h.cs5, h.gs3, h.ds4, h.as4, h.f5]

/-- Uniform stretch gives back the shares two and five. -/
theorem FifthRoute.uniform {X σ : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p)
    (hu : ∀ n, stretch p n = σ) :
    p 66 - p 59 = (X + 2 - 3 * P) + 2 * σ ∧ p 72 - p 65 = (5 - 7 * P - X) + 5 * σ := by
  rw [h.near_gap, h.far_gap]
  simp only [hu]
  constructor <;> ring

/-- **A range of stretch gives the two extremes.** If the octaves above C3 to B4 (keys 48
to 71) stretch by between `a` and `b`, each gap lies between its sizes at the uniform
stretches `a` and `b`, whatever the rest of the keyboard does. -/
theorem FifthRoute.bounded {X a b : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p)
    (hb : InRange p a b 48 71) :
    ((X + 2 - 3 * P) + 2 * a ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ (X + 2 - 3 * P) + 2 * b) ∧
    ((5 - 7 * P - X) + 5 * a ≤ p 72 - p 65 ∧ p 72 - p 65 ≤ (5 - 7 * P - X) + 5 * b) := by
  rw [h.near_gap, h.far_gap]
  have h1 := hb 59 (by norm_num) (by norm_num)
  have h2 := hb 71 (by norm_num) (by norm_num)
  have h3 := hb 48 (by norm_num) (by norm_num)
  have h4 := hb 60 (by norm_num) (by norm_num)
  have h5 := hb 49 (by norm_num) (by norm_num)
  have h6 := hb 61 (by norm_num) (by norm_num)
  have h7 := hb 65 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Within range, the stretch only helps.** If the octaves above C3 to B4 stretch by
between `a ≥ 0` and `b`, with `2 b` and `5 b` no more than the gaps' pure-octave narrowings,
both gap 5ths are at least as wide as on pure octaves and neither is wider than pure. -/
theorem FifthRoute.eased {X a b : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p)
    (hb : InRange p a b 48 71) (ha : 0 ≤ a) (h2 : 2 * b ≤ 4 * P - 2 - X)
    (h5 : 5 * b ≤ X - (5 - 8 * P)) :
    (X + 2 - 3 * P ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ P) ∧
    (5 - 7 * P - X ≤ p 72 - p 65 ∧ p 72 - p 65 ≤ P) := by
  obtain ⟨⟨n1, n2⟩, ⟨f1, f2⟩⟩ := h.bounded hb
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Romantic Meantone in small commas.** With the mean bridge, each gap 5th is half a
syntonic comma narrow, the far one a schisma more, and the stretch eases them by between
`2 a` and `2 b`, and between `5 a` and `5 b`. -/
theorem FifthRoute.commas {a b : ℝ} {p : ℤ → ℝ} (h : FifthRoute mean3 p)
    (hb : InRange p a b 48 71) :
    (P - synt / 2 + 2 * a ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ P - synt / 2 + 2 * b) ∧
    (P - synt / 2 - schisma + 5 * a ≤ p 72 - p 65 ∧
      p 72 - p 65 ≤ P - synt / 2 - schisma + 5 * b) := by
  obtain ⟨⟨n1, n2⟩, ⟨f1, f2⟩⟩ := h.bounded hb
  rw [mean3_eq] at n1 n2 f1 f2
  unfold schisma pyth synt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Romantic Meantone balances at a third of a schisma.** On a uniform stretch, with the
mean bridge, the two gap 5ths are equal exactly when each octave stretches by a third of a
schisma. -/
theorem FifthRoute.balanced_iff {σ : ℝ} {p : ℤ → ℝ} (h : FifthRoute mean3 p)
    (hu : ∀ n, stretch p n = σ) : p 66 - p 59 = p 72 - p 65 ↔ σ = schisma / 3 := by
  obtain ⟨e1, e2⟩ := h.uniform hu
  rw [e1, e2, mean3_eq]
  unfold schisma pyth synt
  constructor <;> intro h <;> linarith

/-- **The Romantic Meantone zone.** On a uniform stretch, with the mean bridge, the two gap
5ths differ by less than a schisma, their difference on pure octaves, exactly when each
octave stretches by more than 0 and less than two thirds of a schisma. -/
theorem FifthRoute.zone_iff {σ : ℝ} {p : ℤ → ℝ} (h : FifthRoute mean3 p)
    (hu : ∀ n, stretch p n = σ) :
    |(p 66 - p 59) - (p 72 - p 65)| < schisma ↔ 0 < σ ∧ σ < 2 * schisma / 3 := by
  obtain ⟨e1, e2⟩ := h.uniform hu
  have hd : (p 66 - p 59) - (p 72 - p 65) = schisma - 3 * σ := by
    rw [e1, e2, mean3_eq]
    unfold schisma pyth synt
    ring
  rw [hd, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The Romantic Meantone zone, note by note.** The two gaps take different octaves, so
the range of stretch must be narrow as well as low: if the octaves above C3 to B4 stretch
by between `a` and `b`, with `2 b ≤ 5 a` and `5 b ≤ 2 a + 2 schisma`, the two gap 5ths
differ by at most a schisma. -/
theorem FifthRoute.zone {a b : ℝ} {p : ℤ → ℝ} (h : FifthRoute mean3 p)
    (hb : InRange p a b 48 71) (h1 : 2 * b ≤ 5 * a) (h2 : 5 * b ≤ 2 * a + 2 * schisma) :
    |(p 66 - p 59) - (p 72 - p 65)| ≤ schisma := by
  obtain ⟨⟨n1, n2⟩, ⟨f1, f2⟩⟩ := h.commas hb
  rw [abs_le]
  constructor <;> linarith

/-- **The bridge as tuned by ear takes half a stretch.** Set F♯4 halfway between the pure
3rd above D4 and the rational 4th below B4, with B4 an octave below B5, the top of chain
one. The bridge is then the mean 3rd less half the stretch of the octave B4–B5. -/
theorem midpoint_bridge {p : ℤ → ℝ} (ha : p 69 - p 62 = P) (he : p 76 - p 69 = P)
    (hb : p 83 - p 76 = P) (hm : p 66 = ((p 62 + L) + (p 71 - (1 - P))) / 2) :
    p 66 - p 62 = mean3 - stretch p 71 / 2 := by
  have e := octave_eq p 71
  norm_num at e
  rw [mean3_eq]
  linarith

/-- **Romantic Meantone as tuned by ear.** With that bridge, B3–F♯4 takes the octave above
B3 and half of the one above B4, and F4–C5 takes its five octaves and the other half. -/
theorem FifthRoute.ear_gaps {p : ℤ → ℝ} (h : FifthRoute (mean3 - stretch p 71 / 2) p) :
    p 66 - p 59 = (P - synt / 2) + stretch p 59 + stretch p 71 / 2 ∧
    p 72 - p 65 = (P - synt / 2 - schisma) + stretch p 48 + stretch p 60 + stretch p 49 +
      stretch p 61 + stretch p 65 + stretch p 71 / 2 := by
  rw [h.near_gap, h.far_gap, mean3_eq]
  unfold schisma pyth synt
  constructor <;> ring

/-- Tuned by ear, on a uniform stretch, the two gap 5ths are equal exactly at a quarter of
a schisma per octave, not a third. -/
theorem FifthRoute.ear_balanced_iff {σ : ℝ} {p : ℤ → ℝ}
    (h : FifthRoute (mean3 - stretch p 71 / 2) p) (hu : ∀ n, stretch p n = σ) :
    p 66 - p 59 = p 72 - p 65 ↔ σ = schisma / 4 := by
  obtain ⟨e1, e2⟩ := h.ear_gaps
  rw [e1, e2]
  simp only [hu]
  constructor <;> intro h' <;> linarith

/-- Tuned by ear, the two gap 5ths differ by less than a schisma exactly when each octave
stretches by more than 0 and less than half a schisma. -/
theorem FifthRoute.ear_zone_iff {σ : ℝ} {p : ℤ → ℝ}
    (h : FifthRoute (mean3 - stretch p 71 / 2) p) (hu : ∀ n, stretch p n = σ) :
    |(p 66 - p 59) - (p 72 - p 65)| < schisma ↔ 0 < σ ∧ σ < schisma / 2 := by
  obtain ⟨e1, e2⟩ := h.ear_gaps
  have hd : (p 66 - p 59) - (p 72 - p 65) = schisma - 4 * σ := by
    rw [e1, e2]
    simp only [hu]
    ring
  rw [hd, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The fourth route, as tuned around C4** (Baroque Clavitone on a piano). Chain one B♭2 F3
C4 G4 D5 A5; the bridge C4–E4; an octave down to E3; a rational 4th down to B2; then B2 F♯3
C♯4 G♯4 D♯5. -/
structure FourthRoute (X : ℝ) (p : ℤ → ℝ) : Prop where
  f3 : p 60 - p 53 = P
  bb2 : p 53 - p 46 = P
  g4 : p 67 - p 60 = P
  d5 : p 74 - p 67 = P
  a5 : p 81 - p 74 = P
  bridge : p 64 - p 60 = X
  fourth : p 52 - p 47 = 1 - P
  fs3 : p 54 - p 47 = P
  cs4 : p 61 - p 54 = P
  gs4 : p 68 - p 61 = P
  ds5 : p 75 - p 68 = P

/-- The 5th E3–B3 is wide by the stretch of the octave B2–B3: its 4th is the rational one. -/
theorem FourthRoute.wide_fifth {X : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p) :
    p 59 - p 52 = P + stretch p 47 := by
  have e1 := octave_eq p 47
  norm_num at e1
  linarith [h.fourth]

/-- The near gap A3–E4 is eased by the two octaves A3–A4 and A4–A5. -/
theorem FourthRoute.near_gap {X : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p) :
    p 64 - p 57 = (X + 2 - 3 * P) + stretch p 57 + stretch p 69 := by
  have e1 := octave_eq p 57
  have e2 := octave_eq p 69
  norm_num at e1 e2
  linarith [h.g4, h.d5, h.a5, h.bridge]

/-- The far gap D♯4–A♯4 is eased by four octaves: B♭2–B♭3, B♭3–B♭4, E3–E4, D♯4–D♯5. -/
theorem FourthRoute.far_gap {X : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p) :
    p 70 - p 63 = (5 - 7 * P - X) + stretch p 46 + stretch p 58 + stretch p 52 +
      stretch p 63 := by
  have e1 := octave_eq p 46
  have e2 := octave_eq p 58
  have e3 := octave_eq p 52
  have e4 := octave_eq p 63
  norm_num at e1 e2 e3 e4
  linarith [h.f3, h.bb2, h.bridge, h.fourth, h.fs3, h.cs4, h.gs4, h.ds5]

/-- The third G3–B3 is the bridge plus the octaves G3–G4 and B2–B3, less the octave
E3–E4. -/
theorem FourthRoute.third_g {X : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p) :
    p 59 - p 55 = X + stretch p 47 + stretch p 55 - stretch p 52 := by
  have e1 := octave_eq p 47
  have e2 := octave_eq p 55
  have e3 := octave_eq p 52
  norm_num at e1 e2 e3
  linarith [h.g4, h.bridge, h.fourth]

/-- Uniform stretch gives back the shares: one on E–B, two and four on the gaps, and the
third on G one stretch wider than the bridge. -/
theorem FourthRoute.uniform {X σ : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p)
    (hu : ∀ n, stretch p n = σ) :
    p 59 - p 52 = P + σ ∧ p 64 - p 57 = (X + 2 - 3 * P) + 2 * σ ∧
    p 70 - p 63 = (5 - 7 * P - X) + 4 * σ ∧ p 59 - p 55 = X + σ := by
  rw [h.wide_fifth, h.near_gap, h.far_gap, h.third_g, hu, hu, hu, hu, hu, hu, hu, hu]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring

/-- **A range of stretch on the fourth route.** If the octaves above B♭2 to A4 (keys 46 to
69) stretch by between `a` and `b`, the wide 5th and the gaps lie between their sizes at
the uniform stretches `a` and `b`. The third on G takes its octaves with both signs, so the
two uniform extremes do not bound it: it can lie a further `b - a` to either side. -/
theorem FourthRoute.bounded {X a b : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p)
    (hb : InRange p a b 46 69) :
    (P + a ≤ p 59 - p 52 ∧ p 59 - p 52 ≤ P + b) ∧
    ((X + 2 - 3 * P) + 2 * a ≤ p 64 - p 57 ∧ p 64 - p 57 ≤ (X + 2 - 3 * P) + 2 * b) ∧
    ((5 - 7 * P - X) + 4 * a ≤ p 70 - p 63 ∧ p 70 - p 63 ≤ (5 - 7 * P - X) + 4 * b) ∧
    (X + 2 * a - b ≤ p 59 - p 55 ∧ p 59 - p 55 ≤ X + 2 * b - a) := by
  rw [h.wide_fifth, h.near_gap, h.far_gap, h.third_g]
  have h1 := hb 47 (by norm_num) (by norm_num)
  have h2 := hb 57 (by norm_num) (by norm_num)
  have h3 := hb 69 (by norm_num) (by norm_num)
  have h4 := hb 46 (by norm_num) (by norm_num)
  have h5 := hb 58 (by norm_num) (by norm_num)
  have h6 := hb 52 (by norm_num) (by norm_num)
  have h7 := hb 63 (by norm_num) (by norm_num)
  have h8 := hb 55 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Baroque Clavitone in small commas.** With the pure bridge, E–B is a 5th plus one
stretch, A–E is a syntonic comma narrow less two stretches, and D♯–A♯ is a schisma narrow
less four stretches. -/
theorem FourthRoute.commas {a b : ℝ} {p : ℤ → ℝ} (h : FourthRoute L p)
    (hb : InRange p a b 46 69) :
    (P + a ≤ p 59 - p 52 ∧ p 59 - p 52 ≤ P + b) ∧
    (P - synt + 2 * a ≤ p 64 - p 57 ∧ p 64 - p 57 ≤ P - synt + 2 * b) ∧
    (P - schisma + 4 * a ≤ p 70 - p 63 ∧ p 70 - p 63 ≤ P - schisma + 4 * b) := by
  obtain ⟨⟨w1, w2⟩, ⟨n1, n2⟩, ⟨f1, f2⟩, -⟩ := h.bounded hb
  unfold schisma pyth synt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Baroque Clavitone's schisma 5th is pure at a quarter of a schisma.** On a uniform
stretch, with the pure bridge, D♯–A♯ is a rational 5th exactly when each octave stretches by
a quarter of a schisma. -/
theorem FourthRoute.pure_iff {σ : ℝ} {p : ℤ → ℝ} (h : FourthRoute L p)
    (hu : ∀ n, stretch p n = σ) : p 70 - p 63 = P ↔ σ = schisma / 4 := by
  obtain ⟨-, -, e, -⟩ := h.uniform hu
  rw [e]
  unfold schisma pyth synt
  constructor <;> intro h <;> linarith

/-- **The Baroque Clavitone zone.** On a uniform stretch, with the pure bridge, D♯–A♯ is
closer to a rational 5th than on pure octaves, where it is a schisma narrow, exactly when
each octave stretches by more than 0 and less than half a schisma. -/
theorem FourthRoute.zone_iff {σ : ℝ} {p : ℤ → ℝ} (h : FourthRoute L p)
    (hu : ∀ n, stretch p n = σ) :
    |p 70 - p 63 - P| < schisma ↔ 0 < σ ∧ σ < schisma / 2 := by
  obtain ⟨-, -, e, -⟩ := h.uniform hu
  have hd : p 70 - p 63 - P = 4 * σ - schisma := by
    rw [e]
    unfold schisma pyth synt
    ring
  rw [hd, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The Baroque Clavitone zone, note by note.** If the octaves above B♭2 to A4 stretch by
between 0 and half a schisma, D♯4–A♯4 is within a schisma of a rational 5th, E3–B3 is at
most half a schisma wide, and A3–E4 is a syntonic comma narrow less at most a schisma. -/
theorem FourthRoute.zone {p : ℤ → ℝ} (h : FourthRoute L p)
    (hb : InRange p 0 (schisma / 2) 46 69) :
    |p 70 - p 63 - P| ≤ schisma ∧ (P ≤ p 59 - p 52 ∧ p 59 - p 52 ≤ P + schisma / 2) ∧
    (P - synt ≤ p 64 - p 57 ∧ p 64 - p 57 ≤ P - synt + schisma) := by
  obtain ⟨⟨w1, w2⟩, ⟨n1, n2⟩, ⟨f1, f2⟩⟩ := h.commas hb
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **The octaves route, as tuned from C♯3** (Stretched Helmholtz on a piano). Chain two F♯2
C♯3 G♯3 D♯4 A♯4 F5 C6; three octaves down to C3; chain one C3 G3 D4 A4 E5 B5. -/
structure OctavesRoute (p : ℤ → ℝ) : Prop where
  fs2 : p 49 - p 42 = P
  gs3 : p 56 - p 49 = P
  ds4 : p 63 - p 56 = P
  as4 : p 70 - p 63 = P
  f5 : p 77 - p 70 = P
  c6 : p 84 - p 77 = P
  g3 : p 55 - p 48 = P
  d4 : p 62 - p 55 = P
  a4 : p 69 - p 62 = P
  e5 : p 76 - p 69 = P
  b5 : p 83 - p 76 = P

/-- The one gap, B3–F♯4, is eased by seven octaves: F♯2–F♯3, F♯3–F♯4, C3–C4, C4–C5, C5–C6,
B3–B4, B4–B5. -/
theorem OctavesRoute.near_gap {p : ℤ → ℝ} (h : OctavesRoute p) :
    p 66 - p 59 = (7 - 11 * P) + stretch p 42 + stretch p 54 + stretch p 48 + stretch p 60 +
      stretch p 72 + stretch p 59 + stretch p 71 := by
  have e1 := octave_eq p 42
  have e2 := octave_eq p 54
  have e3 := octave_eq p 48
  have e4 := octave_eq p 60
  have e5 := octave_eq p 72
  have e6 := octave_eq p 59
  have e7 := octave_eq p 71
  norm_num at e1 e2 e3 e4 e5 e6 e7
  linarith [h.fs2, h.gs3, h.ds4, h.as4, h.f5, h.c6, h.g3, h.d4, h.a4, h.e5, h.b5]

/-- The 5th F–C is rational where it is tuned, F5–C6. An octave lower, F4–C5, it differs by
the two octaves' stretches. -/
theorem OctavesRoute.far_fifth {p : ℤ → ℝ} (h : OctavesRoute p) :
    p 72 - p 65 = P + stretch p 65 - stretch p 72 := by
  have e1 := octave_eq p 65
  have e2 := octave_eq p 72
  norm_num at e1 e2
  linarith [h.c6]

/-- Uniform stretch gives back the share seven, and a rational F–C in every octave. -/
theorem OctavesRoute.uniform {σ : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hu : ∀ n, stretch p n = σ) :
    p 66 - p 59 = (7 - 11 * P) + 7 * σ ∧ p 72 - p 65 = P := by
  rw [h.near_gap, h.far_fifth]
  simp only [hu]
  constructor <;> ring

/-- **A range of stretch on the octaves route.** If the octaves above F♯2 to C5 (keys 42 to
72) stretch by between `a` and `b`, the gap lies between its sizes at the uniform stretches
`a` and `b`. -/
theorem OctavesRoute.bounded {a b : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hb : InRange p a b 42 72) :
    (7 - 11 * P) + 7 * a ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ (7 - 11 * P) + 7 * b := by
  rw [h.near_gap]
  have h1 := hb 42 (by norm_num) (by norm_num)
  have h2 := hb 54 (by norm_num) (by norm_num)
  have h3 := hb 48 (by norm_num) (by norm_num)
  have h4 := hb 60 (by norm_num) (by norm_num)
  have h5 := hb 72 (by norm_num) (by norm_num)
  have h6 := hb 59 (by norm_num) (by norm_num)
  have h7 := hb 71 (by norm_num) (by norm_num)
  constructor <;> linarith

/-- **The four schismatic 3rds around middle C**: A3–C♯4, B3–D♯4, D4–F♯4, E4–G♯4. Each is
five octaves less eight 5ths, plus the stretches of five octaves: the three from C3 to C6
that join the chains, and the two that bring its notes into this register. -/
theorem OctavesRoute.bridge_thirds {p : ℤ → ℝ} (h : OctavesRoute p) :
    p 61 - p 57 = (5 - 8 * P) + stretch p 48 + stretch p 60 + stretch p 72 +
      stretch p 49 + stretch p 57 ∧
    p 63 - p 59 = (5 - 8 * P) + stretch p 48 + stretch p 60 + stretch p 72 +
      stretch p 59 + stretch p 71 ∧
    p 66 - p 62 = (5 - 8 * P) + stretch p 48 + stretch p 60 + stretch p 72 +
      stretch p 42 + stretch p 54 ∧
    p 68 - p 64 = (5 - 8 * P) + stretch p 48 + stretch p 60 + stretch p 72 +
      stretch p 56 + stretch p 64 := by
  have e1 := octave_eq p 48
  have e2 := octave_eq p 60
  have e3 := octave_eq p 72
  have e4 := octave_eq p 49
  have e5 := octave_eq p 57
  have e6 := octave_eq p 59
  have e7 := octave_eq p 71
  have e8 := octave_eq p 42
  have e9 := octave_eq p 54
  have e10 := octave_eq p 56
  have e11 := octave_eq p 64
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [h.fs2, h.gs3, h.ds4, h.as4, h.f5, h.c6, h.g3, h.d4, h.a4, h.e5, h.b5]

/-- Five octaves less eight 5ths is a pure 3rd less a schisma, and the Pythagorean wolf is
a 5th less a syntonic comma and a schisma. -/
lemma helm_commas : 5 - 8 * P = L - schisma ∧ 7 - 11 * P = P - synt - schisma := by
  unfold schisma pyth synt
  constructor <;> ring

/-- **Stretched Helmholtz in small commas.** If the octaves above F♯2 to C5 (keys 42 to 72)
stretch by between `a` and `b`, each schismatic 3rd is a schisma narrow less between `5 a`
and `5 b`, and the tempered 5th is a syntonic comma and a schisma narrow less between `7 a`
and `7 b`. -/
theorem OctavesRoute.commas {a b : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hb : InRange p a b 42 72) :
    (L - schisma + 5 * a ≤ p 61 - p 57 ∧ p 61 - p 57 ≤ L - schisma + 5 * b) ∧
    (L - schisma + 5 * a ≤ p 63 - p 59 ∧ p 63 - p 59 ≤ L - schisma + 5 * b) ∧
    (L - schisma + 5 * a ≤ p 66 - p 62 ∧ p 66 - p 62 ≤ L - schisma + 5 * b) ∧
    (L - schisma + 5 * a ≤ p 68 - p 64 ∧ p 68 - p 64 ≤ L - schisma + 5 * b) ∧
    (P - synt - schisma + 7 * a ≤ p 66 - p 59 ∧
      p 66 - p 59 ≤ P - synt - schisma + 7 * b) := by
  obtain ⟨t1, t2, t3, t4⟩ := h.bridge_thirds
  obtain ⟨c1, c2⟩ := helm_commas
  have g := h.near_gap
  have h1 := hb 48 (by norm_num) (by norm_num)
  have h2 := hb 60 (by norm_num) (by norm_num)
  have h3 := hb 72 (by norm_num) (by norm_num)
  have h4 := hb 49 (by norm_num) (by norm_num)
  have h5 := hb 57 (by norm_num) (by norm_num)
  have h6 := hb 59 (by norm_num) (by norm_num)
  have h7 := hb 71 (by norm_num) (by norm_num)
  have h8 := hb 42 (by norm_num) (by norm_num)
  have h9 := hb 54 (by norm_num) (by norm_num)
  have h10 := hb 56 (by norm_num) (by norm_num)
  have h11 := hb 64 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **The Stretched Helmholtz zone.** If the octaves above F♯2 to C5 stretch by between 0
and two fifths of a schisma, each of the four schismatic 3rds is within a schisma of pure,
and the tempered 5th is a syntonic comma narrow to within a schisma below and nine fifths
of a schisma above. The centre of the zone, a fifth of a schisma, makes the 3rds pure. -/
theorem OctavesRoute.zone {p : ℤ → ℝ} (h : OctavesRoute p)
    (hb : InRange p 0 (2 * schisma / 5) 42 72) :
    |p 61 - p 57 - L| ≤ schisma ∧ |p 63 - p 59 - L| ≤ schisma ∧
    |p 66 - p 62 - L| ≤ schisma ∧ |p 68 - p 64 - L| ≤ schisma ∧
    P - synt - schisma ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ P - synt + 9 / 5 * schisma := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨g1, g2⟩⟩ := h.commas hb
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
    ?_, ?_⟩ <;> linarith

/-- On a uniform stretch the schismatic 3rd is a schisma narrow less five stretches. -/
theorem OctavesRoute.uniform_third {σ : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hu : ∀ n, stretch p n = σ) : p 66 - p 62 = L - schisma + 5 * σ := by
  obtain ⟨-, -, t3, -⟩ := h.bridge_thirds
  rw [t3, hu, hu, hu, hu, hu, helm_commas.1]
  ring

/-- **The 3rds are pure at a fifth of a schisma.** -/
theorem OctavesRoute.pure_iff {σ : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hu : ∀ n, stretch p n = σ) : p 66 - p 62 = L ↔ σ = schisma / 5 := by
  rw [h.uniform_third hu]
  constructor <;> intro h <;> linarith

/-- **The zone is exact for a uniform stretch.** The schismatic 3rd is closer to pure than
on pure octaves, where it is a schisma narrow, exactly when each octave stretches by more
than 0 and less than two fifths of a schisma. -/
theorem OctavesRoute.zone_iff {σ : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hu : ∀ n, stretch p n = σ) :
    |p 66 - p 62 - L| < schisma ↔ 0 < σ ∧ σ < 2 * schisma / 5 := by
  rw [h.uniform_third hu, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The wolf is a syntonic comma at a seventh of a schisma.** On a uniform stretch the
tempered 5th is narrow by exactly a syntonic comma when each octave stretches by a seventh
of a schisma. -/
theorem OctavesRoute.synt_iff {σ : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hu : ∀ n, stretch p n = σ) : p 66 - p 59 = P - synt ↔ σ = schisma / 7 := by
  rw [(h.uniform hu).1, helm_commas.2]
  constructor <;> intro h <;> linarith

/-! ## A range of inharmonicity

Octaves are tuned to the 2nd partial of the lower string, as in `Inharmonicity.lean`: a
string with coefficient `c` stretches its octave by the factor `stretchOf c = 1 + 3 c / 2`. -/

/-- The stretch, in octaves, of an octave tuned to the 2nd partial of a string with
inharmonicity coefficient `c`. -/
noncomputable def octStretch (c : ℝ) : ℝ := logb 2 (Inharmonicity.stretchOf c)

/-- A harmonic string gives a pure octave. -/
lemma octStretch_zero : octStretch 0 = 0 := by
  simp [octStretch, Inharmonicity.stretchOf]

/-- More inharmonicity is more stretch. -/
lemma octStretch_mono {c d : ℝ} (hc : 0 ≤ c) (h : c ≤ d) : octStretch c ≤ octStretch d := by
  unfold octStretch
  apply Real.logb_le_logb_of_le (by norm_num) (Inharmonicity.stretchOf_pos hc)
  unfold Inharmonicity.stretchOf
  linarith

/-- At the Equal Pythagorean coefficient `c*`, each octave is stretched by a seventh of the
Pythagorean comma. -/
lemma octStretch_cStar : octStretch Inharmonicity.cStar = pyth / 7 := by
  have h := congrArg (logb 2) TuningLean.fifth_pure
  rw [Real.logb_rpow_eq_mul_logb_of_pos TuningLean.two_stretch_pos,
    Real.logb_mul (by norm_num) TuningLean.stretch_pos.ne',
    Real.logb_self_eq_one (by norm_num)] at h
  unfold octStretch Inharmonicity.cStar
  rw [Inharmonicity.stretchOf_coeff]
  unfold pyth P
  linarith

/-- An octave tuned to the 2nd partial of its lower string has that string's stretch. -/
theorem stretch_of_partial {p : ℤ → ℝ} {n : ℤ} {c : ℝ} (hc : 0 ≤ c)
    (h : p (n + 12) - p n = logb 2 (Inharmonicity.partialRatio 2 c)) :
    stretch p n = octStretch c := by
  unfold stretch octStretch
  rw [h, Inharmonicity.octave_match,
    Real.logb_mul (by norm_num) (Inharmonicity.stretchOf_pos hc).ne',
    Real.logb_self_eq_one (by norm_num)]
  ring

/-- **A range of inharmonicity is a range of stretch.** If the octaves above keys `lo` to
`hi` are tuned to the 2nd partials of strings whose coefficients lie between `cl` and `ch`,
their stretches lie between those of `cl` and `ch`. Strings outside those keys may have any
coefficient. -/
theorem inRange_of_inharmonicity {p c : ℤ → ℝ} {cl ch : ℝ} {lo hi : ℤ} (hcl : 0 ≤ cl)
    (hm : ∀ n, lo ≤ n → n ≤ hi →
      p (n + 12) - p n = logb 2 (Inharmonicity.partialRatio 2 (c n)))
    (hc : ∀ n, lo ≤ n → n ≤ hi → cl ≤ c n ∧ c n ≤ ch) :
    InRange p (octStretch cl) (octStretch ch) lo hi := by
  intro n h1 h2
  obtain ⟨ha, hb⟩ := hc n h1 h2
  rw [stretch_of_partial (hcl.trans ha) (hm n h1 h2)]
  exact ⟨octStretch_mono hcl ha, octStretch_mono (hcl.trans ha) hb⟩

/-- **From Helmholtz to Equal Pythagorean.** If the strings from F♯2 to C5 have
coefficients between 0 and the Equal Pythagorean `c*`, the one tempered 5th of Stretched
Helmholtz lies between the Pythagorean wolf (harmonic strings) and a rational 5th (Equal
Pythagorean, where all twelve 5ths are rational). This is the whole span of the route, a
Pythagorean comma wide, not a zone: see `OctavesRoute.goldilocks`. -/
theorem OctavesRoute.span {p c : ℤ → ℝ} (h : OctavesRoute p)
    (hm : ∀ n, 42 ≤ n → n ≤ 72 →
      p (n + 12) - p n = logb 2 (Inharmonicity.partialRatio 2 (c n)))
    (hc : ∀ n, 42 ≤ n → n ≤ 72 → 0 ≤ c n ∧ c n ≤ Inharmonicity.cStar) :
    7 - 11 * P ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ P := by
  have hr := inRange_of_inharmonicity le_rfl hm hc
  rw [octStretch_zero, octStretch_cStar] at hr
  obtain ⟨h1, h2⟩ := h.bounded hr
  unfold pyth at h2
  constructor <;> linarith

/-! ## The Stretched Helmholtz zone

The route's own zone is measured in schismas, not in Pythagorean commas. -/

/-- The octave whose coefficient is `coeff (2 ^ x)` stretches by `x`. -/
lemma octStretch_coeff (x : ℝ) : octStretch (Inharmonicity.coeff (2 ^ x)) = x := by
  unfold octStretch
  rw [Inharmonicity.stretchOf_coeff, Real.logb_rpow (by norm_num) (by norm_num)]

/-- The Stretched Helmholtz coefficient: each octave stretches by a fifth of a schisma, and
the four schismatic 3rds are pure. -/
noncomputable def cHelm : ℝ := Inharmonicity.coeff (2 ^ (schisma / 5))

/-- The upper edge of the Stretched Helmholtz zone: twice that stretch. -/
noncomputable def cHelmUp : ℝ := Inharmonicity.coeff (2 ^ (2 * schisma / 5))

lemma octStretch_cHelm : octStretch cHelm = schisma / 5 := octStretch_coeff _

lemma octStretch_cHelmUp : octStretch cHelmUp = 2 * schisma / 5 := octStretch_coeff _

/-- Five octaves at the Stretched Helmholtz stretch make up the schisma, 32805/32768. -/
lemma helm_pow_five : ((2 : ℝ) ^ (schisma / 5)) ^ 5 = 32805 / 32768 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show schisma / 5 * ((5 : ℕ) : ℝ) = schisma by push_cast; ring, schisma_eq]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

lemma helmUp_pow_five : ((2 : ℝ) ^ (2 * schisma / 5)) ^ 5 = (32805 / 32768) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show 2 * schisma / 5 * ((5 : ℕ) : ℝ) = schisma * ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul (by norm_num), Real.rpow_natCast, schisma_eq,
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- The Stretched Helmholtz coefficient is about 0.00015. -/
theorem cHelm_bounds : (0.00015 : ℝ) < cHelm ∧ cHelm < 0.000151 := by
  have h5 := helm_pow_five
  have hpos : (0 : ℝ) < 2 ^ (schisma / 5) := Real.rpow_pos_of_pos (by norm_num) _
  unfold cHelm Inharmonicity.coeff
  constructor
  · by_contra h
    have hs : (2 : ℝ) ^ (schisma / 5) ≤ 1.000225 := by linarith [not_lt.mp h]
    have := pow_le_pow_left₀ hpos.le hs 5
    rw [h5] at this
    norm_num at this
  · by_contra h
    have hs : (1.0002265 : ℝ) ≤ 2 ^ (schisma / 5) := by linarith [not_lt.mp h]
    have := pow_le_pow_left₀ (by norm_num) hs 5
    rw [h5] at this
    norm_num at this

/-- The upper edge of the zone is about 0.0003. -/
theorem cHelmUp_bounds : (0.0003 : ℝ) < cHelmUp ∧ cHelmUp < 0.000302 := by
  have h5 := helmUp_pow_five
  have hpos : (0 : ℝ) < 2 ^ (2 * schisma / 5) := Real.rpow_pos_of_pos (by norm_num) _
  unfold cHelmUp Inharmonicity.coeff
  constructor
  · by_contra h
    have hs : (2 : ℝ) ^ (2 * schisma / 5) ≤ 1.00045 := by linarith [not_lt.mp h]
    have := pow_le_pow_left₀ hpos.le hs 5
    rw [h5] at this
    norm_num at this
  · by_contra h
    have hs : (1.000453 : ℝ) ≤ 2 ^ (2 * schisma / 5) := by linarith [not_lt.mp h]
    have := pow_le_pow_left₀ (by norm_num) hs 5
    rw [h5] at this
    norm_num at this

/-- **The zone in coefficients, exactly.** With every octave tuned to the 2nd partial of a
string of coefficient `c ≥ 0`, the schismatic 3rd, a schisma narrow less five stretches, is
closer to pure than on harmonic strings exactly when `0 < c < cHelmUp`. This is the
counterpart of `Inharmonicity.zone_iff`, about a ninth as wide. -/
theorem helm_zone_iff {c : ℝ} (hc : 0 ≤ c) :
    |5 * octStretch c - schisma| < schisma ↔ 0 < c ∧ c < cHelmUp := by
  have hs := Inharmonicity.stretchOf_pos hc
  have h1 : 0 < octStretch c ↔ 0 < c := by
    unfold octStretch
    rw [Real.logb_pos_iff (by norm_num) hs]
    unfold Inharmonicity.stretchOf
    constructor <;> intro h <;> linarith
  have h2 : octStretch c < 2 * schisma / 5 ↔ c < cHelmUp := by
    unfold octStretch cHelmUp
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hs]
    unfold Inharmonicity.stretchOf Inharmonicity.coeff
    constructor <;> intro h <;> linarith
  rw [abs_lt, ← h1, ← h2]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **The Stretched Helmholtz zone on a piano.** If the strings from F♯2 to C5 have
coefficients between 0 and `cHelmUp`, about 0.0003, each of the four schismatic 3rds around
middle C is within a schisma of pure, and the one tempered 5th is a syntonic comma narrow
to within a schisma below and nine fifths of a schisma above. Strings outside those keys
may have any coefficient. -/
theorem OctavesRoute.goldilocks {p c : ℤ → ℝ} (h : OctavesRoute p)
    (hm : ∀ n, 42 ≤ n → n ≤ 72 →
      p (n + 12) - p n = logb 2 (Inharmonicity.partialRatio 2 (c n)))
    (hc : ∀ n, 42 ≤ n → n ≤ 72 → 0 ≤ c n ∧ c n ≤ cHelmUp) :
    |p 61 - p 57 - L| ≤ schisma ∧ |p 63 - p 59 - L| ≤ schisma ∧
    |p 66 - p 62 - L| ≤ schisma ∧ |p 68 - p 64 - L| ≤ schisma ∧
    P - synt - schisma ≤ p 66 - p 59 ∧ p 66 - p 59 ≤ P - synt + 9 / 5 * schisma := by
  have hr := inRange_of_inharmonicity le_rfl hm hc
  rw [octStretch_zero, octStretch_cHelmUp] at hr
  exact h.zone hr

end Routes

end TuningLean
