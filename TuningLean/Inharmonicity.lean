import Mathlib
import TuningLean.EqualPythagorean

/-!
# Inharmonicity and the Goldilocks zone

The article "Psycho-Acoustic Temperament Hierarchy" models a string with inharmonicity
coefficient `c` by the partial ratios `f(h, c) = h (1 + c (h² - 1) / 2)` (the first-order
form of `h √(1 + B h²)`). Octaves are tuned against the 2nd partial and fifths
fundamental against fundamental. An octave tuned to the 2nd partial is then stretched
by `s(c) = 1 + 3c/2`, and equal temperament on that octave has intervals `(2 s(c))^(k/12)`.

* `octave_match`, `partial_coeff`: the coefficient `c(s) = 2 (s - 1) / 3` puts the 2nd
  partial exactly on the stretched octave `2 s`.
* `closes_iff`: twelve pure fifths close exactly on seven matched octaves if and only if
  `c = c*`, the Equal Pythagorean coefficient. This is the Pythagorean comma spread
  across 7 octaves.
* `interval_continuous`, `interval_strictMonoOn`, `interval_between`, `fifth_between`:
  as `c` goes from 0 to `c*`, every interval moves continuously and monotonically from
  equal temperament to Equal Pythagorean, and the fifth from `2^(7/12)` up to a pure 3/2.
* `zone_iff`: **the Goldilocks zone.** A note's octave-matched fifth is closer to pure
  than the fifth of equal temperament if and only if `0 < c < c↑ = 2 (s*² - 1) / 3`. The
  zone is centred on `c*`, where the fifth is exactly pure, and extends to about twice
  `c*`: higher inharmonicity up to `c↑` still lines up closer to Equal Pythagorean than
  equal temperament does.
* `cStar_bounds`, `cUp_bounds`: `0.0012913 < c* < 0.001292` and
  `0.002585 < c↑ < 0.0025866`.

Whether a particular piano's coefficients lie in the zone is an empirical question,
outside the scope of these proofs.
-/

open Real

namespace TuningLean

namespace Inharmonicity

/-- The ratio of the `h`th partial to the fundamental, for inharmonicity coefficient `c`. -/
noncomputable def partialRatio (h c : ℝ) : ℝ := h * (1 + c / 2 * (h ^ 2 - 1))

/-- The coefficient whose 2nd partial lies on the octave stretched by `s`. -/
noncomputable def coeff (s : ℝ) : ℝ := 2 * (s - 1) / 3

/-- The octave stretch matched to coefficient `c`, tuning the octave to the 2nd partial. -/
noncomputable def stretchOf (c : ℝ) : ℝ := 1 + 3 * c / 2

theorem octave_match (c : ℝ) : partialRatio 2 c = 2 * stretchOf c := by
  unfold partialRatio stretchOf; ring

theorem stretchOf_coeff (s : ℝ) : stretchOf (coeff s) = s := by
  unfold stretchOf coeff; ring

theorem coeff_stretchOf (c : ℝ) : coeff (stretchOf c) = c := by
  unfold stretchOf coeff; ring

/-- The coefficient `c(s)` puts the 2nd partial exactly on the stretched octave `2 s`. -/
theorem partial_coeff (s : ℝ) : partialRatio 2 (coeff s) = 2 * s := by
  rw [octave_match, stretchOf_coeff]

/-- The Equal Pythagorean coefficient `c* = 2 (s* - 1) / 3`. -/
noncomputable def cStar : ℝ := coeff stretch

/-- The upper edge of the Goldilocks zone, `c↑ = 2 (s*² - 1) / 3`. -/
noncomputable def cUp : ℝ := coeff (stretch ^ 2)

lemma stretchOf_pos {c : ℝ} (hc : 0 ≤ c) : 0 < stretchOf c := by
  unfold stretchOf; linarith

lemma one_lt_stretch : 1 < stretch := by linarith [stretch_bounds.1]

/-- **The comma closes across 7 octaves exactly at `c*`.** Twelve pure fifths equal seven
octaves tuned to the 2nd partial if and only if the coefficient is `c*`. -/
theorem closes_iff {c : ℝ} (hc : 0 ≤ c) :
    (partialRatio 2 c) ^ 7 = (3 / 2 : ℝ) ^ 12 ↔ c = cStar := by
  have hs := stretchOf_pos hc
  have h7 : (2 * stretch) ^ 7 = (3 / 2 : ℝ) ^ 12 := by rw [two_stretch_pow_seven]; norm_num
  rw [octave_match, ← h7, pow_left_inj₀ (by positivity) two_stretch_pos.le (by norm_num)]
  unfold cStar coeff stretchOf
  constructor <;> intro h <;> linarith

/-- The equal-tempered interval of `k` steps on the octave matched to coefficient `c`. -/
noncomputable def interval (c : ℝ) (k : ℕ) : ℝ := (2 * stretchOf c) ^ ((k : ℝ) / 12)

theorem interval_zero (k : ℕ) : interval 0 k = 2 ^ ((k : ℝ) / 12) := by
  unfold interval stretchOf; norm_num

theorem interval_cStar (k : ℕ) : interval cStar k = (2 * stretch) ^ ((k : ℝ) / 12) := by
  unfold interval cStar; rw [stretchOf_coeff]

/-- At `c*` the fifth is exactly pure. -/
theorem fifth_cStar : interval cStar 7 = 3 / 2 := by
  rw [interval_cStar]; push_cast; exact fifth_pure

/-- **Continuity**: every interval varies continuously with the coefficient. -/
theorem interval_continuous (k : ℕ) : Continuous fun c => interval c k := by
  unfold interval stretchOf
  apply Continuous.rpow_const
  · fun_prop
  · intro x; right; positivity

/-- **Monotonicity**: every interval grows strictly with the coefficient. -/
theorem interval_strictMonoOn (k : ℕ) (hk : 0 < k) :
    StrictMonoOn (fun c => interval c k) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := Set.mem_Ici.1 hx
  unfold interval
  apply Real.rpow_lt_rpow (by have := stretchOf_pos hx0; positivity)
  · unfold stretchOf; linarith
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity

lemma cStar_nonneg : 0 ≤ cStar := by
  unfold cStar coeff; linarith [one_lt_stretch]

/-- **Between equal temperament and Equal Pythagorean**: for `0 ≤ c ≤ c*`, every interval
lies between its equal-tempered size and its Equal Pythagorean size. -/
theorem interval_between (k : ℕ) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ cStar) :
    2 ^ ((k : ℝ) / 12) ≤ interval c k ∧ interval c k ≤ (2 * stretch) ^ ((k : ℝ) / 12) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) / 12 := by positivity
  rw [← interval_zero, ← interval_cStar]
  unfold interval
  constructor
  · apply Real.rpow_le_rpow (by unfold stretchOf; norm_num) _ hk
    unfold stretchOf; linarith
  · apply Real.rpow_le_rpow (by have := stretchOf_pos h0; positivity) _ hk
    unfold stretchOf; linarith

/-- For `0 ≤ c ≤ c*`, the fifth lies between the equal-tempered fifth and a pure 3/2. -/
theorem fifth_between {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ cStar) :
    (2 : ℝ) ^ ((7 : ℝ) / 12) ≤ interval c 7 ∧ interval c 7 ≤ 3 / 2 := by
  have := interval_between 7 h0 h1
  push_cast at this
  rw [fifth_pure] at this
  exact this

/-- The error of the octave-matched fifth from a pure 3/2, as a natural logarithm. -/
noncomputable def fifthErr (c : ℝ) : ℝ := Real.log (interval c 7 / (3 / 2))

lemma fifthErr_eq {c : ℝ} (hc : 0 ≤ c) :
    fifthErr c = 7 / 12 * (Real.log (stretchOf c) - Real.log stretch) := by
  have hs := stretchOf_pos hc
  have hpos : 0 < interval c 7 := by
    unfold interval; exact Real.rpow_pos_of_pos (by positivity) _
  unfold fifthErr
  rw [Real.log_div hpos.ne' (by norm_num), ← fifth_pure]
  unfold interval
  rw [Real.log_rpow (by positivity), Real.log_rpow two_stretch_pos,
    Real.log_mul two_ne_zero hs.ne', Real.log_mul two_ne_zero stretch_pos.ne']
  push_cast
  ring

/-- **The Goldilocks zone.** For a coefficient `c ≥ 0`, the octave-matched fifth is
strictly closer to pure than the fifth of equal temperament (`c = 0`) if and only if
`0 < c < c↑`. -/
theorem zone_iff {c : ℝ} (hc : 0 ≤ c) :
    |fifthErr c| < |fifthErr 0| ↔ 0 < c ∧ c < cUp := by
  have hs := stretchOf_pos hc
  have hL : 0 < Real.log stretch := Real.log_pos one_lt_stretch
  rw [fifthErr_eq hc, fifthErr_eq le_rfl,
    show stretchOf 0 = 1 by unfold stretchOf; ring, Real.log_one, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 7 / 12), zero_sub, abs_neg, abs_of_pos hL]
  have key : 7 / 12 * |Real.log (stretchOf c) - Real.log stretch| < 7 / 12 * Real.log stretch ↔
      |Real.log (stretchOf c) - Real.log stretch| < Real.log stretch := by
    constructor <;> intro h <;> linarith
  rw [key, abs_sub_lt_iff]
  have hsq : Real.log (stretch ^ 2) = 2 * Real.log stretch := by
    rw [Real.log_pow]; push_cast; ring
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : Real.log 1 < Real.log (stretchOf c) := by rw [Real.log_one]; linarith
      have := (Real.log_lt_log_iff one_pos hs).1 this
      unfold stretchOf at this; linarith
    · have : Real.log (stretchOf c) < Real.log (stretch ^ 2) := by rw [hsq]; linarith
      have := (Real.log_lt_log_iff hs (pow_pos stretch_pos 2)).1 this
      unfold cUp coeff; unfold stretchOf at this; linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : stretchOf c < stretch ^ 2 := by
        unfold cUp coeff at h2; unfold stretchOf; linarith
      have := Real.log_lt_log hs this
      linarith
    · have : 1 < stretchOf c := by unfold stretchOf; linarith
      have := Real.log_pos this
      linarith

/-- Tight bounds on the Equal Pythagorean stretch: `1.001937 < s* < 1.001938`. -/
lemma stretch_bounds_tight : (1.001937 : ℝ) < stretch ∧ stretch < 1.001938 := by
  have h7 := stretch_pow_seven
  unfold pythComma at h7
  constructor
  · by_contra h
    have := pow_le_pow_left₀ stretch_pos.le (not_lt.mp h) 7
    rw [h7] at this
    norm_num at this
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 7
    rw [h7] at this
    norm_num at this

/-- `0.0012913 < c* < 0.001292`. -/
theorem cStar_bounds : (0.0012913 : ℝ) < cStar ∧ cStar < 0.001292 := by
  obtain ⟨lo, hi⟩ := stretch_bounds_tight
  unfold cStar coeff
  constructor <;> linarith

/-- `0.002585 < c↑ < 0.0025866`: the zone extends to about twice `c*`. -/
theorem cUp_bounds : (0.002585 : ℝ) < cUp ∧ cUp < 0.0025866 := by
  obtain ⟨lo, hi⟩ := stretch_bounds_tight
  unfold cUp coeff
  constructor <;> nlinarith

/-- **Example.** A coefficient of 0.002, above `c*`, still gives fifths closer to pure
than equal temperament. -/
example : |fifthErr 0.002| < |fifthErr 0| :=
  (zone_iff (by norm_num)).2 ⟨by norm_num, by linarith [cUp_bounds.1]⟩

end Inharmonicity

end TuningLean
