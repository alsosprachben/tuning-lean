import Mathlib
import TuningLean.Inharmonicity

/-!
# Idealized receptors: what two tones do to one receptor

The articles make claims about hearing. This file gives some of them a mathematical space to
be stated and proved in: the idealized receptive fields of Lindeberg and Friberg
("Idealized computational models for auditory receptive fields", PLOS ONE 10(3), 2015),
whose temporal part is a cascade of first-order integrators. The receptor here is the single
stage: one complex exponential average of the signal, demodulated at the receptor's centre
frequency. It is the receptor of the `recept` and `recept-spiral` programs.

**Nothing here is a claim about ears.** These are theorems about the model. Whether hearing
follows the model is an empirical question, outside these proofs.

**The receptor.** A tone on the receptor's centre passes unchanged. A tone off the centre by
`δ` radians per unit time, held by a receptor of time constant `τ`, passes as
`1 / (1 + i δ τ)` (`response`, with `u = δ τ`). A *sensor* is three or more receptors on one
centre with different time constants, and its *first-order lifecycle* is the pair of first
and second differences of their magnitudes across scale.

**Two tones in one sensor: the factor of two.** Take a tone of amplitude `b` on the centre
and a tone of amplitude `a` off it.

* `magSq_eq`, `on_circle`: the squared magnitude at every scale is a fixed combination of
  one point, which runs once round a circle of radius `2 a b` about `(0, a²)` for each beat.
* `centre_lt_radius_iff`: the origin is inside that circle exactly when `a < 2 b`.
* `scales_agree_iff`, `lifecycle_zero_iff`: three receptors of different scales read the
  same magnitude at one instant only when the off-centre tone is exactly twice the centred
  one and the two are in cancellation. So the lifecycle vector is never zero otherwise.

So the lifecycle goes round once for each beat when the tone on the centre has more than
half the amplitude of the other, a difference of 6 dB, and not at all when it has less. The
result does not depend on how far apart the tones are, on the scales, or on their number.
The counting of turns is an argument on paper from these statements, and is confirmed by
running the programs; it is not formalized here.

**Which partials meet, and how strong they are.** With partials falling 6 dB per octave, the
`k`th has amplitude `1/k`.

* `coinciding_partials`, `half_le_coinciding`, `coinciding_eq_half_iff`: for the interval
  `(n+1)/n` between notes of equal level, the partials that coincide are within a factor of
  two of each other, and exactly a factor of two only for the octave.

**The root of an interval.**

* `common_period_iff`: two tones of frequencies `p g` and `q g`, with `p` and `q` free of
  common factors, repeat together at the frequency `g` and no faster. That is the lower
  note divided by `q`, the *root* of the interval `p/q`.
* `root_lower_octaves_iff`: the root is the lower note, some octaves down, exactly when `q`
  is a power of 2: for `2/1`, `3/2`, `5/4`, `9/8`, `5/2`, `9/2`, and not for `4/3`, `6/5`,
  `5/3` (`three_not_pow_two`, `five_not_pow_two`).
* `superparticular_difference`: the two fundamentals of `(n+1)/n` differ by exactly the
  root, so a receptor wide enough to hold both has a lifecycle that turns at the root.

**The harmonic series, octave by octave.**

* `harmonics_in_octave`, `step_in_octave_le`: the harmonic series doubles its notes with
  each octave up, and a step between neighbours in its `k`th octave is no wider than
  `(2^k + 1) / 2^k`. So the wide ratios lie low in the series: the lowest octave holds only
  the octave, the next the 5th and the 4th.

**Distortion: the root made physical.**

* `pair_periodic`, `distorted_pair_periodic`: the two tones repeat together at the root, and
  so does the pair after any distortion that acts instant by instant. The wave is reshaped
  within the cycle of the pattern, and the cycle is kept.
* `square_law`, `difference_is_root`: a square-law distortion adds the difference tone at
  the full strength of the tones, and for `(n+1)/n` the difference tone is the root. Before
  the distortion nothing sounds at the root; after it a tone does.

**A 5th pure between fundamentals, on stiff strings.**

* `fifth_partials_beat`: when the fundamentals are exactly `3/2` apart, the 3rd partial of
  the lower string and the 2nd of the upper differ by `15/2` times the coefficient times
  the lower frequency.
* `beatless_fifth`: the 5th that brings those partials together has its fundamentals
  `(3 + 12 c) / (2 + 3 c)` apart, which is wider than `3/2`.

**Chains: fundamentals compose, harmonics do not.**

* `octave_of_octave`, `double_octave_off`, `triple_octave_off`: two octaves in a row, each
  tuned to the 2nd partial, leave the 4th partial of the lowest string above the fundamental
  two octaves up, by 18 times the coefficient times the frequency when the strings are
  alike, and by an amount that depends on each string when they are not. Three octaves away
  it is further. So a chain of stretched octaves is aligned only link by link.
* `fifth_chain_root`: every note of a chain of 5ths, pure between fundamentals, is a
  whole-number harmonic of one root, the first note taken down by whole octaves. So any two
  notes of the chain stand at an exact ratio of whole numbers.

* `fifth_chain_error`, `fifth_chain_error_bound`, `octave_error_hidden`: the tuner's own
  error. In a chain of 5ths any two notes are off their exact ratio by the sum of the errors
  of the links between them, so the error can be heard compounding, and it is within `d ε`
  when each of `d` links is within `ε`. In a chain of stretched octaves, an error two
  octaves up leaves the note exactly where a perfect tuning would put it on a string of
  another stiffness, so it cannot be told from the strings.

**Beats that repeat.**

* `beats_periodic_iff`: two beats together make a pattern that repeats exactly when their
  rates are commensurate.
-/

open Complex

namespace TuningLean

namespace Receptor

/-! ## The receptor -/

/-- The steady response of an idealized receptor to a tone of unit amplitude at the relative
offset `u`: the tone's distance from the receptor's centre, in radians per unit time, times
the receptor's time constant. A tone on the centre has `u = 0` and passes unchanged. -/
noncomputable def response (u : ℝ) : ℂ := 1 / (1 + u * I)

/-- What one receptor of relative scale `u` holds: a tone of amplitude `b` on the centre,
and an off-centre tone of amplitude `a` whose phase against the centred tone is `x + y i` at
this instant, with `x² + y² = 1`. -/
noncomputable def held (b a x y u : ℝ) : ℂ := b + a * (x + y * I) * response u

/-- The squared magnitude of what the receptor holds. -/
noncomputable def magSq (b a x y u : ℝ) : ℝ :=
  ((b + a * x) ^ 2 + (b * u + a * y) ^ 2) / (1 + u ^ 2)

/-- The magnitude the receptor reads. -/
noncomputable def mag (b a x y u : ℝ) : ℝ := Real.sqrt (magSq b a x y u)

theorem normSq_held (b a x y u : ℝ) : Complex.normSq (held b a x y u) = magSq b a x y u := by
  have h1 : (1 : ℂ) + u * I ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    simp at h2
  have hinv : (1 / (1 + (u : ℂ) * I)) * (1 + u * I) = 1 := one_div_mul_cancel h1
  have e : held b a x y u * (1 + u * I) =
      ((b + a * x : ℝ) : ℂ) + ((b * u + a * y : ℝ) : ℂ) * I := by
    unfold held response
    push_cast
    linear_combination ((a : ℂ) * (x + y * I)) * hinv
  have n1 : Complex.normSq (1 + (u : ℂ) * I) = 1 + u ^ 2 := by
    have h3 := Complex.normSq_add_mul_I 1 u
    simpa using h3
  have n2 := congrArg Complex.normSq e
  rw [Complex.normSq_mul, n1, Complex.normSq_add_mul_I] at n2
  unfold magSq
  rw [eq_div_iff (by positivity)]
  exact n2

theorem magSq_nonneg (b a x y u : ℝ) : 0 ≤ magSq b a x y u := by
  unfold magSq
  positivity

/-! ## Two tones in one sensor: the factor of two -/

/-- **The squared magnitude at every scale is a fixed combination of one point.** That
point is `(2 a b y, a² + 2 a b x)`. Only its weights `u / (1 + u²)` and `1 / (1 + u²)`
depend on the scale. -/
theorem magSq_eq (b a : ℝ) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (u : ℝ) :
    magSq b a x y u =
      b ^ 2 + ((a ^ 2 + 2 * a * b * x) + 2 * a * b * y * u) / (1 + u ^ 2) := by
  have hu : (1 + u ^ 2) ≠ 0 := by positivity
  unfold magSq
  field_simp
  linear_combination a ^ 2 * h

/-- **The point runs round a circle** of radius `2 a b` about `(0, a²)`, once for each
beat. -/
theorem on_circle (a b : ℝ) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    (2 * a * b * y) ^ 2 + ((a ^ 2 + 2 * a * b * x) - a ^ 2) ^ 2 = (2 * a * b) ^ 2 := by
  linear_combination (2 * a * b) ^ 2 * h

/-- **The origin is inside the circle exactly when the off-centre tone is less than twice
the centred one.** The centre is `a²` from the origin, and the radius is `2 a b`. -/
theorem centre_lt_radius_iff {a b : ℝ} (ha : 0 < a) : a ^ 2 < 2 * a * b ↔ a < 2 * b := by
  constructor
  · intro h
    by_contra hc
    have h1 : 2 * b ≤ a := not_lt.mp hc
    nlinarith
  · intro h
    nlinarith

/-- At cancellation, an off-centre tone of exactly twice the centred one leaves every scale
reading the amplitude of the centred tone. -/
theorem magSq_cancel (b u : ℝ) : magSq b (2 * b) (-1) 0 u = b ^ 2 := by
  have hu : (1 + u ^ 2) ≠ 0 := by positivity
  unfold magSq
  field_simp
  ring

/-- **The factor of two.** A tone of amplitude `b` on the centre and a tone of amplitude `a`
off it are held by receptors of three different scales. The three read the same magnitude at
one instant exactly when the off-centre tone is twice the centred one and the two are in
cancellation. This does not depend on the scales, or on how far off the centre the second
tone is. -/
theorem scales_agree_iff {b a x y : ℝ} (hb : 0 < b) (ha : 0 < a) (h : x ^ 2 + y ^ 2 = 1)
    {u₀ u₁ u₂ : ℝ} (h01 : u₀ ≠ u₁) (h12 : u₁ ≠ u₂) (h02 : u₀ ≠ u₂) :
    (magSq b a x y u₀ = magSq b a x y u₁ ∧ magSq b a x y u₁ = magSq b a x y u₂) ↔
      a = 2 * b ∧ x = -1 := by
  obtain ⟨P, hP⟩ : ∃ P, P = a ^ 2 + 2 * a * b * x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * a * b * y := ⟨_, rfl⟩
  have key : ∀ u, magSq b a x y u = b ^ 2 + (P + Q * u) / (1 + u ^ 2) := fun u => by
    rw [magSq_eq b a h u, hP, hQ]
  constructor
  · rintro ⟨e1, e2⟩
    rw [key, key] at e1 e2
    obtain ⟨k, hk⟩ : ∃ k, k = (P + Q * u₁) / (1 + u₁ ^ 2) := ⟨_, rfl⟩
    have p0 : (0 : ℝ) < 1 + u₀ ^ 2 := by positivity
    have p1 : (0 : ℝ) < 1 + u₁ ^ 2 := by positivity
    have p2 : (0 : ℝ) < 1 + u₂ ^ 2 := by positivity
    have q1 : P + Q * u₁ = k * (1 + u₁ ^ 2) := by
      rw [hk]
      field_simp
    have q0 : P + Q * u₀ = k * (1 + u₀ ^ 2) := by
      have h0 : (P + Q * u₀) / (1 + u₀ ^ 2) = k := by linarith
      rwa [div_eq_iff p0.ne'] at h0
    have q2 : P + Q * u₂ = k * (1 + u₂ ^ 2) := by
      have h2 : (P + Q * u₂) / (1 + u₂ ^ 2) = k := by linarith
      rwa [div_eq_iff p2.ne'] at h2
    have s01 : Q = k * (u₀ + u₁) := by
      have h3 : (u₀ - u₁) * (Q - k * (u₀ + u₁)) = 0 := by linear_combination q0 - q1
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact absurd (sub_eq_zero.mp h') h01
      · linarith
    have s12 : Q = k * (u₁ + u₂) := by
      have h3 : (u₁ - u₂) * (Q - k * (u₁ + u₂)) = 0 := by linear_combination q1 - q2
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact absurd (sub_eq_zero.mp h') h12
      · linarith
    have hk0 : k = 0 := by
      have h3 : k * (u₀ - u₂) = 0 := by linear_combination s12 - s01
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact h'
      · exact absurd (sub_eq_zero.mp h') h02
    have hQ0 : Q = 0 := by rw [s01, hk0, zero_mul]
    have hP0 : P = 0 := by
      rw [hk0, hQ0] at q1
      linarith
    have hy : y = 0 := by
      have h3 : 2 * a * b * y = 0 := by rw [← hQ]; exact hQ0
      have hab : (2 * a * b) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h3).resolve_left hab
    have hx2 : x ^ 2 = 1 := by
      rw [hy] at h
      linarith
    have hax : a + 2 * b * x = 0 := by
      have h3 : a * (a + 2 * b * x) = 0 := by linear_combination hP0 - hP
      exact (mul_eq_zero.mp h3).resolve_left ha.ne'
    have hxneg : x < 0 := by nlinarith
    have hx : x = -1 := by
      have h3 : (x - 1) * (x + 1) = 0 := by linear_combination hx2
      rcases mul_eq_zero.mp h3 with h' | h'
      · linarith
      · linarith
    refine ⟨?_, hx⟩
    rw [hx] at hax
    linarith
  · rintro ⟨rfl, rfl⟩
    have hy2 : y ^ 2 = 0 := by linarith [show ((-1 : ℝ)) ^ 2 = 1 by norm_num]
    have hy : y = 0 := by simpa using hy2
    rw [hy]
    constructor <;> rw [magSq_cancel, magSq_cancel]

/-- **The first-order lifecycle vector is zero only at the switch.** The first and second
differences of the magnitudes across three scales both vanish exactly when the off-centre
tone is twice the centred one and the two are in cancellation. For any other pair of
amplitudes the lifecycle has a direction at every instant. -/
theorem lifecycle_zero_iff {b a x y : ℝ} (hb : 0 < b) (ha : 0 < a) (h : x ^ 2 + y ^ 2 = 1)
    {u₀ u₁ u₂ : ℝ} (h01 : u₀ ≠ u₁) (h12 : u₁ ≠ u₂) (h02 : u₀ ≠ u₂) :
    (mag b a x y u₁ - mag b a x y u₀ = 0 ∧
        mag b a x y u₂ - 2 * mag b a x y u₁ + mag b a x y u₀ = 0) ↔
      a = 2 * b ∧ x = -1 := by
  rw [← scales_agree_iff hb ha h h01 h12 h02]
  unfold mag
  constructor
  · rintro ⟨e1, e2⟩
    have r01 : Real.sqrt (magSq b a x y u₀) = Real.sqrt (magSq b a x y u₁) := by linarith
    have r12 : Real.sqrt (magSq b a x y u₁) = Real.sqrt (magSq b a x y u₂) := by linarith
    exact ⟨(Real.sqrt_inj (magSq_nonneg _ _ _ _ _) (magSq_nonneg _ _ _ _ _)).mp r01,
      (Real.sqrt_inj (magSq_nonneg _ _ _ _ _) (magSq_nonneg _ _ _ _ _)).mp r12⟩
  · rintro ⟨e1, e2⟩
    rw [← e2, e1]
    constructor <;> ring

/-! ## Which partials meet, and how strong they are -/

/-- **The partials that coincide.** For the interval `(n+1)/n` between two notes of equal
level whose `k`th partial has amplitude `1/k`, the `(n+1)`th partial of the lower note meets
the `n`th of the upper. The weaker is `n/(n+1)` of the stronger. -/
theorem coinciding_partials {n : ℕ} (hn : 0 < n) :
    (1 / ((n : ℝ) + 1)) / (1 / (n : ℝ)) = n / (n + 1) := by
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- So the weaker of the two is never less than half the stronger. -/
theorem half_le_coinciding {n : ℕ} (hn : 0 < n) : (1 : ℝ) / 2 ≤ n / (n + 1) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- It is exactly half only for the octave. -/
theorem coinciding_eq_half_iff {n : ℕ} : (n : ℝ) / (n + 1) = 1 / 2 ↔ n = 1 := by
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff h2 (by norm_num)]
  constructor
  · intro h
    have h3 : (n : ℝ) = 1 := by linarith
    exact_mod_cast h3
  · rintro rfl
    norm_num

/-! ## The root of an interval -/

/-- **The common periods of two tones.** Two tones of frequencies `p g` and `q g`, with `p`
and `q` whole numbers free of common factors, both repeat after a time `t` exactly when
`t g` is a whole number. So the two together repeat at the frequency `g`, and no faster. -/
theorem common_period_iff {p q : ℕ} (hpq : Nat.Coprime p q) (g t : ℝ) :
    ((∃ m : ℤ, t * (p * g) = m) ∧ ∃ n : ℤ, t * (q * g) = n) ↔ ∃ k : ℤ, t * g = k := by
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    obtain ⟨s, r, hsr⟩ := Nat.isCoprime_iff_coprime.mpr hpq
    have hR : (s : ℝ) * p + r * q = 1 := by exact_mod_cast hsr
    refine ⟨s * m + r * n, ?_⟩
    push_cast
    linear_combination (s : ℝ) * hm + (r : ℝ) * hn - t * g * hR
  · rintro ⟨k, hk⟩
    refine ⟨⟨p * k, ?_⟩, ⟨q * k, ?_⟩⟩
    · push_cast
      linear_combination (p : ℝ) * hk
    · push_cast
      linear_combination (q : ℝ) * hk

/-- **The root is the lower note, some octaves down, exactly when the denominator is a power
of 2.** For the interval `p/q` above a lower note `f`, the root is `f / q`. -/
theorem root_lower_octaves_iff {f : ℝ} (hf : f ≠ 0) {q : ℕ} (hq : 0 < q) :
    (∃ k : ℕ, f / q = f / 2 ^ k) ↔ ∃ k : ℕ, q = 2 ^ k := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_eq_div_iff hq0 h2] at hk
    have h3 : (q : ℝ) = 2 ^ k := by
      have h4 : f * ((q : ℝ) - 2 ^ k) = 0 := by linear_combination -hk
      rcases mul_eq_zero.mp h4 with h' | h'
      · exact absurd h' hf
      · linarith
    exact_mod_cast h3
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; rfl⟩

private theorem odd_not_pow_two {m : ℕ} (hm : m % 2 = 1) (h1 : m ≠ 1) :
    ¬ ∃ k : ℕ, m = 2 ^ k := by
  rintro ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h1 (pow_zero 2)
  · have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega

/-- 3 is not a power of 2: the root of a 4th `4/3`, and of a major 6th `5/3`, is not the
lower note. -/
theorem three_not_pow_two : ¬ ∃ k : ℕ, 3 = 2 ^ k := odd_not_pow_two (by norm_num) (by norm_num)

/-- 5 is not a power of 2: the root of a minor 3rd `6/5` is not the lower note. -/
theorem five_not_pow_two : ¬ ∃ k : ℕ, 5 = 2 ^ k := odd_not_pow_two (by norm_num) (by norm_num)

/-- 2, 4 and 8 are: the roots of `3/2`, `5/4` and `9/8` are their lower notes. -/
theorem pow_two_examples : (∃ k : ℕ, 2 = 2 ^ k) ∧ (∃ k : ℕ, 4 = 2 ^ k) ∧ ∃ k : ℕ, 8 = 2 ^ k :=
  ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩

/-- **The two fundamentals of `(n+1)/n` differ by exactly the root.** -/
theorem superparticular_difference (n : ℕ) (g : ℝ) : ((n : ℝ) + 1) * g - n * g = g := by
  ring

/-! ## The harmonic series, octave by octave -/

/-- **The harmonic series doubles its notes with each octave up.** The harmonics from the
`2^k`th up to, but not including, the `2^(k+1)`th fill one octave of the series, and there
are `2^k` of them: one in the lowest octave, two in the next, four in the next. -/
theorem harmonics_in_octave (k : ℕ) : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
  rw [Nat.card_Ico, pow_succ]
  omega

/-- **So the wide intervals lie low.** A step between neighbouring harmonics in the `k`th
octave of the series is `(n+1)/n` with `n` at least `2^k`, so it is no wider than
`(2^k + 1) / 2^k`: the octave in the lowest octave of the series, a 5th at most in the
next, a major 3rd at most in the one after. -/
theorem step_in_octave_le {k n : ℕ} (hn : 2 ^ k ≤ n) :
    ((n : ℝ) + 1) / n ≤ ((2 : ℝ) ^ k + 1) / 2 ^ k := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hr : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le h2 hr
  rw [div_le_div_iff₀ hn0 h2]
  nlinarith

/-! ## Distortion: the root made physical

The two tones of an interval repeat together at the root (`common_period_iff`), but neither
tone is at the root: there the pitch of the pair is only implied. A distortion that acts on
the sound instant by instant changes that. -/

/-- **The two tones of an interval repeat together at the root.** -/
theorem pair_periodic (p q : ℕ) {g : ℝ} (hg : g ≠ 0) (t : ℝ) :
    Real.cos (2 * Real.pi * (p * g) * (t + 1 / g)) +
        Real.cos (2 * Real.pi * (q * g) * (t + 1 / g)) =
      Real.cos (2 * Real.pi * (p * g) * t) + Real.cos (2 * Real.pi * (q * g) * t) := by
  have e1 : 2 * Real.pi * (p * g) * (t + 1 / g) =
      2 * Real.pi * (p * g) * t + ((p : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
  have e2 : 2 * Real.pi * (q * g) * (t + 1 / g) =
      2 * Real.pi * (q * g) * t + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
  rw [e1, e2, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- **A distortion keeps the period.** Whatever its shape `F`, a distortion that acts on the
sound instant by instant leaves a sound that still repeats at the root. The wave is reshaped
within each cycle of the interval's pattern, and the cycle itself is kept. -/
theorem distorted_pair_periodic (F : ℝ → ℝ) (p q : ℕ) {g : ℝ} (hg : g ≠ 0) (t : ℝ) :
    F (Real.cos (2 * Real.pi * (p * g) * (t + 1 / g)) +
        Real.cos (2 * Real.pi * (q * g) * (t + 1 / g))) =
      F (Real.cos (2 * Real.pi * (p * g) * t) + Real.cos (2 * Real.pi * (q * g) * t)) := by
  rw [pair_periodic p q hg t]

/-- **A square-law distortion puts the difference tone into the sound.** The square of two
tones holds a steady part, the octave of each tone, their sum tone, and their difference
tone at the full strength of the tones themselves. -/
theorem square_law (A B : ℝ) :
    (Real.cos A + Real.cos B) ^ 2 =
      1 + Real.cos (2 * A) / 2 + Real.cos (2 * B) / 2 + Real.cos (A - B) + Real.cos (A + B) := by
  rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.cos_two_mul]
  ring

/-- **For the interval `(n+1)/n`, that difference tone is the root.** So the distortion puts
a sounding tone where before there was only the repeat of the pattern. -/
theorem difference_is_root (n : ℕ) (g t : ℝ) :
    2 * Real.pi * (((n : ℝ) + 1) * g) * t - 2 * Real.pi * (n * g) * t = 2 * Real.pi * g * t := by
  ring

/-! ## A 5th pure between fundamentals, on stiff strings -/

open Inharmonicity in
/-- **What the partials do when the fundamentals are pure.** On strings of coefficient `c`,
with the fundamentals exactly `3/2` apart, the 3rd partial of the lower string is above the
2nd partial of the upper by `15/2` times the coefficient times the lower frequency. -/
theorem fifth_partials_beat (c f : ℝ) :
    partialRatio 3 c * f - partialRatio 2 c * (3 / 2 * f) = 15 / 2 * c * f := by
  unfold partialRatio
  ring

open Inharmonicity in
/-- **The 5th that brings those partials together** has its fundamentals
`(3 + 12 c) / (2 + 3 c)` apart. -/
theorem beatless_fifth {c : ℝ} (hc : 0 ≤ c) (f : ℝ) :
    partialRatio 3 c * f = partialRatio 2 c * ((3 + 12 * c) / (2 + 3 * c) * f) := by
  have h : (2 + 3 * c) ≠ 0 := by positivity
  unfold partialRatio
  field_simp
  ring

/-- That 5th is wider than `3/2` on any stiff string. -/
theorem beatless_fifth_wider {c : ℝ} (hc : 0 < c) : (3 : ℝ) / 2 < (3 + 12 * c) / (2 + 3 * c) := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-! ## Chains: fundamentals compose, harmonics do not

An octave is tuned by bringing the 2nd partial of the lower string onto the fundamental of
the upper. A 5th of this project is pure between the two fundamentals. The two kinds of
link behave differently in a chain. -/

open Inharmonicity in
/-- **The octave of the octave is not the 4th partial.** Tune two octaves in a row, each to
the 2nd partial, on strings of coefficients `c₀` and `c₁`. The 4th partial of the lowest
string then stands above the fundamental two octaves up by `24 c₀ - 6 c₁ - 9 c₀ c₁` times
the lowest frequency. The amount depends on both strings, so it scatters as they do. -/
theorem octave_of_octave (c₀ c₁ : ℝ) :
    partialRatio 4 c₀ - partialRatio 2 c₀ * partialRatio 2 c₁ =
      24 * c₀ - 6 * c₁ - 9 * c₀ * c₁ := by
  unfold partialRatio
  ring

open Inharmonicity in
/-- **A chain of stretched octaves aligns only one octave away.** With one coefficient for
the strings, the 4th partial is above the octave of the octave by `18 c - 9 c²`, which is
positive for every stiffness met in practice. -/
theorem double_octave_off {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    partialRatio 2 c * partialRatio 2 c < partialRatio 4 c := by
  have h := octave_of_octave c c
  nlinarith

open Inharmonicity in
/-- Three octaves away it is further: the 8th partial is above the third octave by
`216 c - 54 c² - 27 c³`. -/
theorem triple_octave_off (c : ℝ) :
    partialRatio 8 c - partialRatio 2 c ^ 3 = 216 * c - 54 * c ^ 2 - 27 * c ^ 3 := by
  unfold partialRatio
  ring

/-- **A chain of pure 5ths has only whole-number ratios, the whole chain through.** Every
note of a chain of `k` 5ths, pure between fundamentals, is a whole-number harmonic of one
root: the first note, taken down `k` octaves. So any two notes of the chain, however far
apart, stand at an exact ratio of whole numbers. -/
theorem fifth_chain_root (f : ℝ) {j k : ℕ} (hj : j ≤ k) :
    (3 / 2 : ℝ) ^ j * f = ((3 ^ j * 2 ^ (k - j) : ℕ) : ℝ) * (f / 2 ^ k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [div_pow, pow_add]
  field_simp

/-- **In a chain of 5ths the tuner's error can be heard compounding.** Pitches are in
octaves. If link `l` of a chain of 5ths is off a pure 5th `P` by `e l`, any two notes of the
chain are off their exact whole-number ratio by the sum of the errors of the links between
them, and by nothing else. The ratio they should have is known, so what is heard is the
error. -/
theorem fifth_chain_error (t : ℕ → ℝ) (P : ℝ) (e : ℕ → ℝ) (h : ∀ l, t (l + 1) = t l + P + e l)
    (i d : ℕ) : t (i + d) - t i = d * P + ∑ l ∈ Finset.range d, e (i + l) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← add_assoc, h (i + d)]
    push_cast
    linarith

/-- **Within a range of error.** If every link of a chain of 5ths is within `ε` of pure,
two notes `d` links apart are within `d ε` of their exact ratio. -/
theorem fifth_chain_error_bound (t : ℕ → ℝ) (P ε : ℝ) (e : ℕ → ℝ)
    (h : ∀ l, t (l + 1) = t l + P + e l) (he : ∀ l, |e l| ≤ ε) (i d : ℕ) :
    |t (i + d) - t i - d * P| ≤ d * ε := by
  rw [fifth_chain_error t P e h, add_sub_cancel_left]
  calc |∑ l ∈ Finset.range d, e (i + l)| ≤ ∑ l ∈ Finset.range d, |e (i + l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range d, ε := Finset.sum_le_sum fun l _ => he _
    _ = d * ε := by simp

open Inharmonicity in
/-- **In a chain of stretched octaves it cannot.** Two octaves up, an error `e` in the
second octave puts the note exactly where a perfect tuning would put it on a string of
another stiffness. So from two octaves away the error cannot be told from the strings, and
it has to be found by other checks. -/
theorem octave_error_hidden (c₀ c₁ e : ℝ) :
    ∃ c₁' : ℝ, partialRatio 2 c₀ * (partialRatio 2 c₁ * (1 + e)) =
      partialRatio 2 c₀ * partialRatio 2 c₁' :=
  ⟨c₁ + e * (2 + 3 * c₁) / 3, by unfold partialRatio; ring⟩

/-! ## Beats that repeat -/

/-- **Two beats make a pattern that repeats exactly when their rates are commensurate.**
With rates `r₁` and `r₂`, the two beats together return to the same pattern after some time
exactly when a whole number of one beat equals a whole number of the other. -/
theorem beats_periodic_iff {r₁ r₂ : ℝ} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
    (∃ T : ℝ, T ≠ 0 ∧ ∀ t : ℝ,
        Real.cos (2 * Real.pi * r₁ * (t + T)) + Real.cos (2 * Real.pi * r₂ * (t + T)) =
          Real.cos (2 * Real.pi * r₁ * t) + Real.cos (2 * Real.pi * r₂ * t)) ↔
      ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ (n : ℝ) * r₁ = m * r₂ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · rintro ⟨T, hT, hper⟩
    have h0 := hper 0
    simp only [zero_add, mul_zero, Real.cos_zero] at h0
    have c1 := Real.cos_le_one (2 * Real.pi * r₁ * T)
    have c2 := Real.cos_le_one (2 * Real.pi * r₂ * T)
    have e1 : Real.cos (2 * Real.pi * r₁ * T) = 1 := by linarith
    have e2 : Real.cos (2 * Real.pi * r₂ * T) = 1 := by linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp e1
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp e2
    have hm' : (m : ℝ) = r₁ * T := by
      have h3 : (2 * Real.pi) * ((m : ℝ) - r₁ * T) = 0 := by linear_combination hm
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact absurd h' hpi
      · linarith
    have hn' : (n : ℝ) = r₂ * T := by
      have h3 : (2 * Real.pi) * ((n : ℝ) - r₂ * T) = 0 := by linear_combination hn
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact absurd h' hpi
      · linarith
    refine ⟨m, n, ?_, ?_, ?_⟩
    · intro h
      rw [h] at hm'
      exact mul_ne_zero h₁ hT (by simpa using hm'.symm)
    · intro h
      rw [h] at hn'
      exact mul_ne_zero h₂ hT (by simpa using hn'.symm)
    · rw [hm', hn']
      ring
  · rintro ⟨m, n, hm, hn, h⟩
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    refine ⟨m / r₁, div_ne_zero hmr h₁, fun t => ?_⟩
    have e1 : 2 * Real.pi * r₁ * (t + m / r₁) = 2 * Real.pi * r₁ * t + m * (2 * Real.pi) := by
      field_simp
    have e2 : 2 * Real.pi * r₂ * (t + m / r₁) = 2 * Real.pi * r₂ * t + n * (2 * Real.pi) := by
      field_simp
      linear_combination -h
    rw [e1, e2, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

end Receptor

end TuningLean
