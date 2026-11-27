import Mathlib

/-!
# Equal Pythagorean Temperament

Formal statements from the article "Equal Pythagorean Temperament"
(https://spatiotemporal.io/clavitone.html).

Notation used in the article:
* `p = 3^12 / 2^19`, the Pythagorean comma.
* `s = p^(1/7)`, the Equal Pythagorean octave stretch.
* `2s`, the stretched octave.

Main results:
* `fifth_pure`          : `(2s)^(7/12) = 3/2`, so every equal-tempered fifth is a pure 3/2.
* `circle_entry`        : the Pythagorean and the Equal forms of every circle-of-fifths
                          entry agree: `(3/2)^i (2s)^(-o) = (2s)^((7i - 12o)/12)`.
* `comma_cancels`       : the Equal Pythagorean comma `3^12 / (2^12 (2s)^7)` is exactly 1.
* `stretch_bounds`      : `1.0019 < s < 1.002`.
* `log2_fifth_irrational` : `log₂(3/2)` is irrational, so no circle of pure fifths
                          closes on pure octaves.
* `comma_mul`, `steps_53` : the two step sizes of a two-step circle differ by that
                          circle's own comma (the algebraic half of the step theorem).
-/

open Real

namespace TuningLean

/-! ## The Pythagorean comma and the Equal Pythagorean stretch -/

/-- The Pythagorean comma `p = 3^12 / 2^19 = 531441 / 524288`. -/
noncomputable def pythComma : ℝ := 3 ^ 12 / 2 ^ 19

lemma pythComma_pos : 0 < pythComma := by unfold pythComma; positivity

lemma one_lt_pythComma : 1 < pythComma := by unfold pythComma; norm_num

/-- The Equal Pythagorean stretch `s = p^(1/7)`: the comma spread over 7 octaves. -/
noncomputable def stretch : ℝ := pythComma ^ ((1 : ℝ) / 7)

lemma stretch_pos : 0 < stretch := rpow_pos_of_pos pythComma_pos _

lemma two_stretch_pos : 0 < 2 * stretch := by have := stretch_pos; positivity

lemma stretch_pow_seven : stretch ^ 7 = pythComma := by
  unfold stretch
  rw [← rpow_natCast, ← rpow_mul pythComma_pos.le]
  norm_num

/-- The key step of the article: seven stretched octaves equal twelve pure fifths,
`(2s)^7 = 3^12 / 2^12`. -/
lemma two_stretch_pow_seven : (2 * stretch) ^ 7 = 3 ^ 12 / 2 ^ 12 := by
  rw [mul_pow, stretch_pow_seven]
  unfold pythComma
  norm_num

/-! ## Every fifth is pure, and the comma vanishes -/

/-- **All fifths are pure.** In Equal Pythagorean Temperament the equal-tempered fifth,
seven twelfths of a stretched octave, is exactly `3/2`. -/
theorem fifth_pure : (2 * stretch) ^ ((7 : ℝ) / 12) = 3 / 2 := by
  rw [show (7 : ℝ) / 12 = ((7 : ℕ) : ℝ) * (1 / 12) by norm_num,
    rpow_mul two_stretch_pos.le, rpow_natCast, two_stretch_pow_seven,
    show (3 : ℝ) ^ 12 / 2 ^ 12 = (3 / 2) ^ (12 : ℕ) by norm_num,
    ← rpow_natCast, ← rpow_mul (by norm_num)]
  norm_num

/-- Stacking `i` pure fifths is the same as `7i/12` stretched octaves. -/
theorem fifths_pow (i : ℕ) : (3 / 2 : ℝ) ^ i = (2 * stretch) ^ ((7 * i : ℝ) / 12) := by
  rw [← fifth_pure, ← rpow_natCast, ← rpow_mul two_stretch_pos.le]
  congr 1
  ring

/-- **The Pythagorean form equals the Equal form** for every entry of the circle of
fifths: `i` pure fifths lowered by `o` stretched octaves is `(2s)^((7i - 12o)/12)`.
This is the table "The Circle of 5ths With Equally Stretched Octaves". -/
theorem circle_entry (i : ℕ) (o : ℤ) :
    (3 / 2 : ℝ) ^ i * (2 * stretch) ^ (-(o : ℝ)) =
      (2 * stretch) ^ (((7 * i : ℝ) - 12 * o) / 12) := by
  rw [fifths_pow, ← rpow_add two_stretch_pos]
  congr 1
  ring

/-- **Equal Pythagorean has no comma**: `3^12 / (2^12 (2s)^7) = 1`. -/
theorem comma_cancels : (3 : ℝ) ^ 12 / (2 ^ 12 * (2 * stretch) ^ 7) = 1 := by
  rw [two_stretch_pow_seven]
  norm_num

/-- The twelfth entry of the circle (`i = 12`, `o = 7`) lands exactly on the first. -/
theorem circle_closes : (3 / 2 : ℝ) ^ 12 * (2 * stretch) ^ (-((7 : ℤ) : ℝ)) = 1 := by
  rw [circle_entry]
  norm_num

/-- The stretch is tiny: `1.0019 < s < 1.002`, i.e. about 3.35 cents per octave. -/
theorem stretch_bounds : (1.0019 : ℝ) < stretch ∧ stretch < 1.002 := by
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

/-! ## No circle of pure fifths closes on pure octaves -/

/-- **`log₂(3/2)` is irrational.** Equivalently `3^a ≠ 2^b` for `a ≥ 1`, so a stack of
pure fifths never lands exactly on a pure octave: every circle has a nonzero comma. -/
theorem log2_fifth_irrational : Irrational (logb 2 (3 / 2)) := by
  rintro ⟨q, hq⟩
  have key : (2 : ℝ) ^ (q : ℝ) = 3 / 2 := by
    rw [hq, rpow_logb] <;> norm_num
  have hnum : ((q.num : ℤ) : ℝ) = (q : ℝ) * (q.den : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (Rat.mul_den_eq_num q)
    push_cast at this
    exact this.symm
  -- `2^num = (3/2)^den`
  have hpow : (2 : ℝ) ^ ((q.num : ℤ) : ℝ) = (3 / 2) ^ q.den := by
    rw [hnum, rpow_mul (by norm_num), key, rpow_natCast]
  have hden : 1 ≤ q.den := q.pos
  -- the right side exceeds 1, so `num > 0`
  have hgt : (1 : ℝ) < (3 / 2) ^ q.den := one_lt_pow₀ (by norm_num) (by omega)
  have hpos : 0 < q.num := by
    by_contra h
    have : (2 : ℝ) ^ ((q.num : ℤ) : ℝ) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact_mod_cast not_lt.mp h)
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.num = n := ⟨q.num.toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
  rw [hn] at hpow
  push_cast at hpow
  rw [rpow_natCast, div_pow] at hpow
  -- clear denominators: `2^(n + den) = 3^den`, even = odd
  have hnat : 2 ^ (n + q.den) = 3 ^ q.den := by
    have h2 : (0 : ℝ) < 2 ^ q.den := by positivity
    have : (2 : ℝ) ^ (n + q.den) = 3 ^ q.den := by
      rw [pow_add, hpow, div_mul_cancel₀ _ h2.ne']
    exact_mod_cast this
  have heven : Even (2 ^ (n + q.den)) := (Nat.even_pow).2 ⟨even_two, by omega⟩
  rw [hnat, Nat.even_pow] at heven
  exact absurd heven.1 (by decide)

/-! ## The two step sizes of a circle differ by its comma

For a circle of `m` fifths spanning `d` octaves, the comma is `(3/2)^m / 2^d`, an exact
rational number. A two-step circle of `N = m₊ + m₋` fifths (`D = d₊ + d₋` octaves) has
an upward step equal to the above-1 comma of `m₊` and a step equal to the reciprocal of
the below-1 comma of `m₋`. Their ratio is the product of the two commas, which is the
`N`-comma. (That the sorted circle's steps *are* those two commas is the three-gap
theorem, not formalized here yet.)
-/

/-- The comma of `m` fifths over `d` octaves, `(3/2)^m / 2^d`, as an exact rational. -/
def comma (m d : ℕ) : ℚ := (3 / 2) ^ m / 2 ^ d

/-- A comma as a ratio of integers, `3^m / 2^(m+d)`. -/
theorem comma_eq (m d : ℕ) : comma m d = 3 ^ m / 2 ^ (m + d) := by
  unfold comma
  rw [div_pow, pow_add, div_div]

/-- Decide `1 < comma m d` by comparing integers `2^(m+d) < 3^m`. -/
theorem one_lt_comma_iff (m d : ℕ) : 1 < comma m d ↔ 2 ^ (m + d) < 3 ^ m := by
  rw [comma_eq, one_lt_div (by positivity)]
  norm_cast

/-- Decide `comma m d < 1` by comparing integers `3^m < 2^(m+d)`. -/
theorem comma_lt_one_iff (m d : ℕ) : comma m d < 1 ↔ 3 ^ m < 2 ^ (m + d) := by
  rw [comma_eq, div_lt_one (by positivity)]
  norm_cast

/-- Commas multiply as their fifth and octave counts add. -/
theorem comma_mul (m₁ d₁ m₂ d₂ : ℕ) :
    comma m₁ d₁ * comma m₂ d₂ = comma (m₁ + m₂) (d₁ + d₂) := by
  unfold comma
  rw [pow_add, pow_add]
  field_simp

/-- The 53-note circle: its steps are the 12-comma (above 1, the Pythagorean comma) and
the reciprocal of the 41-comma (below 1), and their ratio is the 53-comma (Mercator's). -/
theorem steps_53 :
    1 < comma 12 7 ∧ comma 41 24 < 1 ∧ 1 < comma 53 31 ∧
      comma 12 7 / (comma 41 24)⁻¹ = comma 53 31 := by
  refine ⟨(one_lt_comma_iff _ _).2 (by norm_num), (comma_lt_one_iff _ _).2 (by norm_num),
    (one_lt_comma_iff _ _).2 (by norm_num), ?_⟩
  rw [div_inv_eq_mul, comma_mul]

set_option exponentiation.threshold 600 in
/-- The 359-note circle: steps from the 53-comma and the 306-comma. -/
theorem steps_359 :
    1 < comma 53 31 ∧ comma 306 179 < 1 ∧ 1 < comma 359 210 ∧
      comma 53 31 / (comma 306 179)⁻¹ = comma 359 210 := by
  refine ⟨(one_lt_comma_iff _ _).2 (by norm_num), (comma_lt_one_iff _ _).2 (by norm_num),
    (one_lt_comma_iff _ _).2 (by norm_num), ?_⟩
  rw [div_inv_eq_mul, comma_mul]

/-- Unimodular identities between consecutive record commas, which make the previous
fifth count the modular inverse used to step through the sorted circle. -/
theorem unimodular :
    (53 : ℤ) * 7 - 12 * 31 = -1 ∧ (359 : ℤ) * 31 - 53 * 210 = -1 ∧
      (31 * 12) % 53 = 1 ∧ (210 * 53) % 359 = 1 := by
  decide

end TuningLean
