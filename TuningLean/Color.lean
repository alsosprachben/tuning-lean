import Mathlib
import TuningLean.Triangle

/-!
# The amount of color, and how it is spread

`Triangle.lean` gives each hybrid circle its place: three shares of the comma. This file
gives the amount of its color and counts the keys the color is spread over, and so says in
what sense Equal Pythagorean has no color, Baroque Clavitone the most, and Romantic Meantone
the most spread.

The amount is the contrast: how much wider the widest of the twelve major 3rds is than the
narrowest. The twelve 3rds of a circle always average a third of the octave
(`HybridMean.thirds_sum`), so color is only ever a difference between keys.

Any circle of twelve 5ths:

* `circle_shares`: the octaves and the twelve 5ths share the comma, thirteen shares in all.
* `third_of_fifths`: a 3rd is narrower than Pythagorean by the shares of the four 5ths it
  spans and two sevenths of the octaves' share.
* `two_chains_iff`: the hybrid circles are exactly the circles with ten of those shares
  nothing, so the triangle is one face of all the circles.
* `contrast_le_pyth`: with pure octaves and no 5th wider than pure, the contrast is at most
  the Pythagorean comma.
* `contrast_le_synt`: with no 3rd narrower than pure as well, it is at most the syntonic
  comma.

In the triangle:

* `contrast_eq`: **the contrast is the larger of the two gap 5ths' shares.**
* `contrast_eq_zero_iff`: no contrast exactly at the corner of the octaves, Equal
  Pythagorean.
* `contrast_eq_pyth_iff`: the whole comma exactly at the two corners of pure octaves.
* `contrast_eq_synt_iff`: **the most color with no 3rd narrower than pure is Baroque
  Clavitone's**, a syntonic comma, reached only there and a tritone away.
* `contrast_ge_half`, `contrast_eq_half_iff`, `base_least_iff`: the contrast is at least half
  of what the octaves leave, and exactly half where the two gaps take alike. With pure
  octaves that is the middle of the side.
* `contrast_apex`, `contrast_meantone`, `contrast_baroque`, `contrast_helmholtz`,
  `color_order`: nothing, half a comma and half a schisma, a syntonic comma, a Pythagorean
  comma. Each is less than the next.

How the color is spread:

* `good_thirds_bound_stretched`, `at_most_eight_stretched`, `at_most_four_stretched`: in any
  circle with no 5th wider than pure, on any octave no narrower than pure, at most eight 3rds
  lie within half a syntonic comma of pure, and at most four are pure. These are
  `HybridMean.at_most_eight` and `HybridMean.at_most_four` without the pure octaves.
* `good_count_shares`: the 3rds within half a syntonic comma of pure are the four across each
  gap whose share, with two sevenths of the octaves', is at least half a syntonic comma.
* `eight_good_region`, `eight_good_octave`: the circles with eight good 3rds are a small
  triangle within the triangle, and none has an octave more than a third of a schisma wide.
* `meantone_eight_iff`, `eight_good_top`: **Romantic Meantone is a side of that region.** It
  keeps its eight good 3rds while its octaves are stretched by up to a third of a schisma,
  and it is the only circle with eight at that octave.
* `meantone_balanced_iff`: there its two gaps take alike.
* `meantone_helmholtz`: stretched further it meets Stretched Helmholtz.

The pure 3rd here is 5/4, as on strings with no inharmonicity.
-/

open Real Finset

namespace TuningLean

namespace HybridMean

/-! ## Any circle of twelve 5ths -/

/-- **Thirteen shares of the comma.** In any closed circle of twelve 5ths on the octave `o`,
the seven octave stretches and how far each 5th is narrow of pure add up to the Pythagorean
comma. -/
theorem circle_shares (f : ℕ → ℝ) (o : ℝ) (hclose : ∑ i ∈ range 12, f i = 7 * o) :
    shareOct o + ∑ i ∈ range 12, (P - f i) = pyth := by
  rw [Finset.sum_sub_distrib, hclose]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold shareOct pyth
  push_cast
  ring

/-- **A 3rd, from the shares of its 5ths.** A major 3rd is narrower than Pythagorean by the
shares of the four 5ths it spans, and by two sevenths of the octaves' share. -/
theorem third_of_fifths (f : ℕ → ℝ) (o : ℝ) (i : ℕ) :
    third f o i = L + synt - 2 / 7 * shareOct o -
      ((P - f (i % 12)) + (P - f ((i + 1) % 12)) + (P - f ((i + 2) % 12)) +
        (P - f ((i + 3) % 12))) := by
  unfold third shareOct synt
  ring

/-- **The triangle is one face of all the circles.** A closed circle of twelve 5ths has its
ten chain 5ths pure exactly when it is a hybrid circle, of some bridge. -/
theorem two_chains_iff (f : ℕ → ℝ) (o : ℝ) (hclose : ∑ i ∈ range 12, f i = 7 * o) :
    (∀ k < 12, k ≠ 5 → k ≠ 11 → f k = P) ↔ ∃ X, ∀ k < 12, f k = fifth o X k := by
  constructor
  · intro h
    refine ⟨f 5 - 2 * o + 3 * P, fun k hk => ?_⟩
    by_cases h5 : k = 5
    · subst h5
      rw [fifth_gap1]
      ring
    by_cases h11 : k = 11
    · subst h11
      rw [fifth_gap2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hclose
      linarith [h 0 (by norm_num) (by norm_num) (by norm_num),
        h 1 (by norm_num) (by norm_num) (by norm_num),
        h 2 (by norm_num) (by norm_num) (by norm_num),
        h 3 (by norm_num) (by norm_num) (by norm_num),
        h 4 (by norm_num) (by norm_num) (by norm_num),
        h 6 (by norm_num) (by norm_num) (by norm_num),
        h 7 (by norm_num) (by norm_num) (by norm_num),
        h 8 (by norm_num) (by norm_num) (by norm_num),
        h 9 (by norm_num) (by norm_num) (by norm_num),
        h 10 (by norm_num) (by norm_num) (by norm_num)]
    · rw [h k hk h5 h11, fifth_pure o _ hk h5 h11]
  · rintro ⟨X, hX⟩ k hk h5 h11
    rw [hX k hk, fifth_pure o X hk h5 h11]

/-! ## The contrast -/

/-- The widest of the twelve major 3rds of a circle. -/
noncomputable def widest (f : ℕ → ℝ) (o : ℝ) : ℝ := (range 12).sup' ⟨0, by simp⟩ (third f o)

/-- The narrowest of the twelve major 3rds of a circle. -/
noncomputable def narrowest (f : ℕ → ℝ) (o : ℝ) : ℝ := (range 12).inf' ⟨0, by simp⟩ (third f o)

/-- The contrast of a circle, the amount of its color: how much wider its widest major 3rd is
than its narrowest. -/
noncomputable def contrast (f : ℕ → ℝ) (o : ℝ) : ℝ := widest f o - narrowest f o

/-- With no 5th wider than pure, no 3rd is wider than Pythagorean. -/
theorem widest_le (f : ℕ → ℝ) (o : ℝ) (hnarrow : ∀ i < 12, f i ≤ P) :
    widest f o ≤ 4 * P - 2 * o := by
  unfold widest
  apply Finset.sup'_le
  intro i _
  have h := fun j => hnarrow (j % 12) (Nat.mod_lt _ (by norm_num))
  unfold third
  linarith [h i, h (i + 1), h (i + 2), h (i + 3)]

/-- With pure octaves and no 5th wider than pure, no 3rd is narrower than Pythagorean by more
than the Pythagorean comma. -/
theorem le_narrowest (f : ℕ → ℝ) (hclose : ∑ i ∈ range 12, f i = 7)
    (hnarrow : ∀ i < 12, f i ≤ P) : 4 * P - 2 - pyth ≤ narrowest f 1 := by
  unfold narrowest
  apply Finset.le_inf'
  intro i hi
  have hi' := Finset.mem_range.1 hi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hclose
  have h0 := hnarrow 0 (by norm_num)
  have h1 := hnarrow 1 (by norm_num)
  have h2 := hnarrow 2 (by norm_num)
  have h3 := hnarrow 3 (by norm_num)
  have h4 := hnarrow 4 (by norm_num)
  have h5 := hnarrow 5 (by norm_num)
  have h6 := hnarrow 6 (by norm_num)
  have h7 := hnarrow 7 (by norm_num)
  have h8 := hnarrow 8 (by norm_num)
  have h9 := hnarrow 9 (by norm_num)
  have h10 := hnarrow 10 (by norm_num)
  have h11 := hnarrow 11 (by norm_num)
  unfold third pyth
  interval_cases i <;> simp only [Nat.reduceAdd, Nat.reduceMod] <;> linarith

/-- **No circle has more contrast than the Pythagorean comma**, with pure octaves and no 5th
wider than pure. -/
theorem contrast_le_pyth (f : ℕ → ℝ) (hclose : ∑ i ∈ range 12, f i = 7)
    (hnarrow : ∀ i < 12, f i ≤ P) : contrast f 1 ≤ pyth := by
  unfold contrast
  linarith [widest_le f 1 hnarrow, le_narrowest f hclose hnarrow]

/-- **With no 3rd narrower than pure, no circle has more contrast than the syntonic comma**,
with pure octaves and no 5th wider than pure. -/
theorem contrast_le_synt (f : ℕ → ℝ) (hnarrow : ∀ i < 12, f i ≤ P)
    (hpure : ∀ i < 12, L ≤ third f 1 i) : contrast f 1 ≤ synt := by
  have h1 := widest_le f 1 hnarrow
  have h2 : L ≤ narrowest f 1 :=
    Finset.le_inf' _ _ fun i hi => hpure i (Finset.mem_range.1 hi)
  unfold contrast synt
  linarith

/-! ## The contrast in the triangle -/

private lemma twelve_cases {i : ℕ} (hi : i < 12) :
    (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) ∨ (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) ∨
      (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) := by
  omega

/-- In the triangle, the widest 3rds are the four inside a chain. -/
theorem widest_eq (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    widest (fifth o X) o = L + synt - 2 / 7 * shareOct o := by
  obtain ⟨hc, hb, hg⟩ := thirds_of_shares o X
  unfold widest
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    rcases twelve_cases (Finset.mem_range.1 hi) with h | h | h
    · rw [hc i h]
    · rw [hb i h]
      linarith
    · rw [hg i h]
      linarith
  · rw [← hc 0 (by norm_num)]
    exact Finset.le_sup' _ (Finset.mem_range.2 (by norm_num))

/-- In the triangle, the narrowest 3rds are the four across the gap with the larger share. -/
theorem narrowest_eq (o X : ℝ) (h : 0 ≤ max (shareOne o X) (shareTwo o X)) :
    narrowest (fifth o X) o =
      L + synt - 2 / 7 * shareOct o - max (shareOne o X) (shareTwo o X) := by
  obtain ⟨hc, hb, hg⟩ := thirds_of_shares o X
  unfold narrowest
  apply le_antisymm
  · rcases le_total (shareOne o X) (shareTwo o X) with hm | hm
    · rw [max_eq_right hm, ← hg 8 (by norm_num)]
      exact Finset.inf'_le _ (Finset.mem_range.2 (by norm_num))
    · rw [max_eq_left hm, ← hb 2 (by norm_num)]
      exact Finset.inf'_le _ (Finset.mem_range.2 (by norm_num))
  · apply Finset.le_inf'
    intro i hi
    have m1 := le_max_left (shareOne o X) (shareTwo o X)
    have m2 := le_max_right (shareOne o X) (shareTwo o X)
    rcases twelve_cases (Finset.mem_range.1 hi) with hi | hi | hi
    · rw [hc i hi]
      linarith
    · rw [hb i hi]
      linarith
    · rw [hg i hi]
      linarith

/-- **The contrast is the larger gap's share.** In the triangle, the amount of color is the
larger of the shares of the comma the two gap 5ths take. -/
theorem contrast_eq (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    contrast (fifth o X) o = max (shareOne o X) (shareTwo o X) := by
  unfold contrast
  rw [widest_eq o X h1 h2, narrowest_eq o X (le_max_of_le_left h1)]
  ring

/-- **No color, exactly at the corner of the octaves.** -/
theorem contrast_eq_zero_iff (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    contrast (fifth o X) o = 0 ↔ o = apexO ∧ X = apexX := by
  rw [contrast_eq o X h1 h2]
  have m1 := le_max_left (shareOne o X) (shareTwo o X)
  have m2 := le_max_right (shareOne o X) (shareTwo o X)
  constructor
  · intro h
    have e1 : shareOne o X = 0 := by linarith
    have e2 : shareTwo o X = 0 := by linarith
    rw [shareOne_eq] at e1
    rw [shareTwo_eq] at e2
    unfold apexO apexX
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rw [corner_oct.2.1, corner_oct.2.2, max_self]

/-- In the triangle, the contrast is at most what the octaves leave of the comma. -/
theorem contrast_le (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    contrast (fifth o X) o ≤ pyth - shareOct o := by
  rw [contrast_eq o X h1 h2]
  have hsum := shares_sum o X
  exact max_le (by linarith) (by linarith)

/-- **The whole comma of contrast, exactly at the two corners of pure octaves**: Stretched
Helmholtz with pure octaves, and the same circle a tritone away. -/
theorem contrast_eq_pyth_iff (o X : ℝ) (h0 : 0 ≤ shareOct o) (h1 : 0 ≤ shareOne o X)
    (h2 : 0 ≤ shareTwo o X) :
    contrast (fifth o X) o = pyth ↔ o = 1 ∧ (X = helmX 1 ∨ X = 4 * P - 2) := by
  have hp := pyth_pos
  constructor
  · intro h
    rw [contrast_eq o X h1 h2] at h
    have hsum := shares_sum o X
    have ho : o = 1 := by
      have m1 := le_max_left (shareOne o X) (shareTwo o X)
      have m2 := le_max_right (shareOne o X) (shareTwo o X)
      rcases max_choice (shareOne o X) (shareTwo o X) with hm | hm
      · rw [hm] at h
        unfold shareOct at *
        linarith
      · rw [hm] at h
        unfold shareOct at *
        linarith
    subst ho
    refine ⟨rfl, ?_⟩
    rw [shareOne_eq, shareTwo_eq] at hsum
    rcases max_choice (shareOne 1 X) (shareTwo 1 X) with hm | hm
    · left
      rw [hm, shareOne_eq] at h
      unfold helmX pyth at *
      linarith
    · right
      rw [hm, shareTwo_eq] at h
      unfold pyth at *
      linarith
  · rintro ⟨rfl, rfl | rfl⟩
    · rw [contrast_eq 1 _ h1 h2, corner_one.2.1, corner_one.2.2, max_eq_left hp.le]
    · rw [contrast_eq 1 _ h1 h2, corner_two.2.1, corner_two.2.2, max_eq_right hp.le]

/-- A schisma is less than an eighth of a syntonic comma. -/
lemma eight_schisma_lt : 8 * schisma < synt := by
  have h := eight_pyth_lt
  unfold schisma
  linarith

/-- **The most color with no 3rd narrower than pure is Baroque Clavitone's.** In the
triangle, if no 3rd is narrower than pure, the contrast is a syntonic comma exactly at
Baroque Clavitone's circle and the same circle a tritone away. -/
theorem contrast_eq_synt_iff (o X : ℝ) (h0 : 0 ≤ shareOct o) (h1 : 0 ≤ shareOne o X)
    (h2 : 0 ≤ shareTwo o X) (hpure : ∀ i < 12, L ≤ third (fifth o X) o i) :
    contrast (fifth o X) o = synt ↔ o = 1 ∧ (X = L ∨ X = mirror 1 L) := by
  have hs := synt_pos
  have hc := schisma_pos
  have h8 := eight_schisma_lt
  constructor
  · intro h
    rw [contrast_eq o X h1 h2] at h
    obtain ⟨-, hb, hg⟩ := thirds_of_shares o X
    have p1 := hpure 2 (by norm_num)
    have p2 := hpure 8 (by norm_num)
    rw [hb 2 (by norm_num)] at p1
    rw [hg 8 (by norm_num)] at p2
    have ho : o = 1 := by
      rcases max_choice (shareOne o X) (shareTwo o X) with hm | hm
      · rw [hm] at h
        unfold shareOct at *
        linarith
      · rw [hm] at h
        unfold shareOct at *
        linarith
    subst ho
    refine ⟨rfl, ?_⟩
    rcases max_choice (shareOne 1 X) (shareTwo 1 X) with hm | hm
    · left
      rw [hm, shareOne_eq] at h
      unfold synt at h
      linarith
    · right
      rw [hm, shareTwo_eq] at h
      unfold mirror
      unfold synt at h
      linarith
  · rintro ⟨rfl, rfl | rfl⟩
    · rw [contrast_eq 1 _ h1 h2, baroque_shares.2.1, baroque_shares.2.2,
        max_eq_left (by linarith)]
    · rw [contrast_eq 1 _ h1 h2, (mirror_shares 1 L).1, (mirror_shares 1 L).2,
        baroque_shares.2.1, baroque_shares.2.2, max_eq_right (by linarith)]

/-- In the triangle, the contrast is at least half of what the octaves leave of the comma. -/
theorem contrast_ge_half (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    (pyth - shareOct o) / 2 ≤ contrast (fifth o X) o := by
  rw [contrast_eq o X h1 h2]
  have hsum := shares_sum o X
  have m1 := le_max_left (shareOne o X) (shareTwo o X)
  have m2 := le_max_right (shareOne o X) (shareTwo o X)
  linarith

/-- **The least color for its octaves is where the two gaps take alike.** -/
theorem contrast_eq_half_iff (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    contrast (fifth o X) o = (pyth - shareOct o) / 2 ↔ shareOne o X = shareTwo o X := by
  rw [contrast_eq o X h1 h2]
  have hsum := shares_sum o X
  have m1 := le_max_left (shareOne o X) (shareTwo o X)
  have m2 := le_max_right (shareOne o X) (shareTwo o X)
  constructor
  · intro h
    linarith
  · intro h
    rw [h, max_self]
    linarith

/-- **With pure octaves, the least color is at the middle of the side**, half a schisma below
the mean 3rd, and it is half the comma. -/
theorem base_least_iff (X : ℝ) (h1 : 0 ≤ shareOne 1 X) (h2 : 0 ≤ shareTwo 1 X) :
    contrast (fifth 1 X) 1 = pyth / 2 ↔ X = mean3 - schisma / 2 := by
  rw [← middle_iff, ← contrast_eq_half_iff 1 X h1 h2, corner_one.1, sub_zero]

/-! ## The three temperaments, by amount of color -/

/-- Equal Pythagorean has no contrast. -/
theorem contrast_apex : contrast (fifth apexO apexX) apexO = 0 :=
  (contrast_eq_zero_iff apexO apexX (by rw [corner_oct.2.1]) (by rw [corner_oct.2.2])).2
    ⟨rfl, rfl⟩

/-- Romantic Meantone's contrast is half a syntonic comma and a schisma: half a schisma more
than the least of the side of pure octaves. -/
theorem contrast_meantone :
    contrast (fifth 1 mean3) 1 = synt / 2 + schisma ∧
      contrast (fifth 1 mean3) 1 = pyth / 2 + schisma / 2 := by
  have hs := synt_pos
  have hc := schisma_pos
  have e : contrast (fifth 1 mean3) 1 = synt / 2 + schisma := by
    rw [contrast_eq 1 mean3 (by rw [meantone_shares.2.1]; linarith)
      (by rw [meantone_shares.2.2]; linarith), meantone_shares.2.1, meantone_shares.2.2,
      max_eq_right (by linarith)]
  refine ⟨e, ?_⟩
  rw [e]
  unfold schisma
  ring

/-- Baroque Clavitone's contrast is a syntonic comma. -/
theorem contrast_baroque : contrast (fifth 1 L) 1 = synt := by
  have hs := synt_pos
  have hc := schisma_pos
  have h8 := eight_schisma_lt
  rw [contrast_eq 1 L (by rw [baroque_shares.2.1]; linarith)
    (by rw [baroque_shares.2.2]; linarith), baroque_shares.2.1, baroque_shares.2.2,
    max_eq_left (by linarith)]

/-- Stretched Helmholtz with pure octaves has the whole Pythagorean comma of contrast. -/
theorem contrast_helmholtz : contrast (fifth 1 (helmX 1)) 1 = pyth := by
  have hp := pyth_pos
  rw [contrast_eq 1 (helmX 1) (by rw [corner_one.2.1]; linarith)
    (by rw [corner_one.2.2]), corner_one.2.1, corner_one.2.2, max_eq_left hp.le]

/-- **From no color to the most.** Equal Pythagorean has less contrast than Romantic
Meantone, Romantic Meantone less than Baroque Clavitone, and Baroque Clavitone less than
Stretched Helmholtz with pure octaves. -/
theorem color_order :
    contrast (fifth apexO apexX) apexO < contrast (fifth 1 mean3) 1 ∧
      contrast (fifth 1 mean3) 1 < contrast (fifth 1 L) 1 ∧
      contrast (fifth 1 L) 1 < contrast (fifth 1 (helmX 1)) 1 := by
  have hs := synt_pos
  have hc := schisma_pos
  have h8 := eight_schisma_lt
  rw [contrast_apex, contrast_meantone.1, contrast_baroque, contrast_helmholtz]
  unfold schisma at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ## How the color is spread -/

/-- With no 5th wider than pure, the octaves take at most the whole comma. -/
theorem shareOct_le (f : ℕ → ℝ) (o : ℝ) (hclose : ∑ i ∈ range 12, f i = 7 * o)
    (hnarrow : ∀ i < 12, f i ≤ P) : shareOct o ≤ pyth := by
  have hle : ∑ i ∈ range 12, f i ≤ ∑ _i ∈ range 12, P :=
    Finset.sum_le_sum fun i hi => hnarrow i (Finset.mem_range.1 hi)
  rw [hclose] at hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  push_cast at hle
  unfold shareOct pyth
  linarith

/-- **The 3rds share a fixed budget, on any octave.** In a closed circle of twelve 5ths with
no 5th wider than pure, the 3rds within `t` of pure (or narrower) number `k` with
`k (synt - t - 2 (o - 1)) ≤ 4 (pyth - 7 (o - 1))`. This is `good_thirds_bound` with the
octaves taking their share. -/
theorem good_thirds_bound_stretched (f : ℕ → ℝ) (o t : ℝ)
    (hclose : ∑ i ∈ range 12, f i = 7 * o) (hnarrow : ∀ i < 12, f i ≤ P) :
    (((range 12).filter fun i => third f o i ≤ L + t).card : ℝ) *
        (synt - t - 2 / 7 * shareOct o) ≤ 4 * (pyth - shareOct o) := by
  classical
  have hnn : ∀ i ∈ range 12, 0 ≤ 4 * P - 2 * o - third f o i := by
    intro i _
    have h := fun j => hnarrow (j % 12) (Nat.mod_lt _ (by norm_num))
    unfold third
    linarith [h i, h (i + 1), h (i + 2), h (i + 3)]
  have htot : ∑ i ∈ range 12, (4 * P - 2 * o - third f o i) = 4 * (pyth - shareOct o) := by
    rw [Finset.sum_sub_distrib, thirds_sum f o hclose]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold pyth shareOct
    push_cast
    ring
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun i => third f o i ≤ L + t) (range 12)) (fun i hi _ => hnn i hi)
  have hcard := Finset.card_nsmul_le_sum ((range 12).filter fun i => third f o i ≤ L + t)
    (fun i => 4 * P - 2 * o - third f o i) (synt - t - 2 / 7 * shareOct o) (by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      unfold synt shareOct
      linarith)
  rw [nsmul_eq_mul] at hcard
  linarith

/-- **At most eight good 3rds, on any octave no narrower than pure.** In a closed circle of
twelve 5ths with no 5th wider than pure, at most eight of the twelve 3rds lie within half a
syntonic comma of pure. -/
theorem at_most_eight_stretched (f : ℕ → ℝ) (o : ℝ) (ho : 1 ≤ o)
    (hclose : ∑ i ∈ range 12, f i = 7 * o) (hnarrow : ∀ i < 12, f i ≤ P) :
    ((range 12).filter fun i => third f o i ≤ L + synt / 2).card ≤ 8 := by
  classical
  by_contra h
  have h9 : (9 : ℝ) ≤ ((range 12).filter fun i => third f o i ≤ L + synt / 2).card := by
    exact_mod_cast (by omega : 9 ≤ ((range 12).filter fun i => third f o i ≤ L + synt / 2).card)
  have hb := good_thirds_bound_stretched f o (synt / 2) hclose hnarrow
  have ha := shareOct_le f o hclose hnarrow
  have h0 : 0 ≤ shareOct o := by
    unfold shareOct
    linarith
  have hs := synt_pos
  have h4 := four_pyth_lt
  have h8 := eight_pyth_lt
  have hpos : 0 < synt - synt / 2 - 2 / 7 * shareOct o := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h9 hpos.le]

/-- **At most four pure 3rds, on any octave no narrower than pure.** In a closed circle of
twelve 5ths with no 5th wider than pure, at most four of the twelve 3rds are pure or
narrower. -/
theorem at_most_four_stretched (f : ℕ → ℝ) (o : ℝ) (ho : 1 ≤ o)
    (hclose : ∑ i ∈ range 12, f i = 7 * o) (hnarrow : ∀ i < 12, f i ≤ P) :
    ((range 12).filter fun i => third f o i ≤ L).card ≤ 4 := by
  classical
  by_contra h
  have h5 : (5 : ℝ) ≤ ((range 12).filter fun i => third f o i ≤ L).card := by
    exact_mod_cast (by omega : 5 ≤ ((range 12).filter fun i => third f o i ≤ L).card)
  have hb := good_thirds_bound_stretched f o 0 hclose hnarrow
  simp only [add_zero, sub_zero] at hb
  have ha := shareOct_le f o hclose hnarrow
  have h0 : 0 ≤ shareOct o := by
    unfold shareOct
    linarith
  have hs := synt_pos
  have h4 := four_pyth_lt
  have hpos : 0 < synt - 2 / 7 * shareOct o := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h5 hpos.le]

/-- **The count of good 3rds, from the shares.** With no 5th wider than pure, the 3rds within
half a syntonic comma of pure (or narrower) are the four across each gap whose share, with
two sevenths of the octaves' share, is at least half a syntonic comma. The four inside a
chain are never among them. -/
theorem good_count_shares (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    ((range 12).filter fun i => third (fifth o X) o i ≤ L + synt / 2).card =
      (if synt / 2 ≤ shareOne o X + 2 / 7 * shareOct o then 4 else 0) +
        (if synt / 2 ≤ shareTwo o X + 2 / 7 * shareOct o then 4 else 0) := by
  classical
  have hs := synt_pos
  have h4 := four_pyth_lt
  have hsum := shares_sum o X
  obtain ⟨hc, hb, hg⟩ := thirds_of_shares o X
  have hpy : ∀ i, (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) →
      (third (fifth o X) o i ≤ L + synt / 2 ↔ False) := by
    intro i hi
    rw [hc i hi, iff_false, not_le]
    linarith
  have hn : ∀ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
      (third (fifth o X) o i ≤ L + synt / 2 ↔
        synt / 2 ≤ shareOne o X + 2 / 7 * shareOct o) := by
    intro i hi
    rw [hb i hi]
    constructor <;> intro h <;> linarith
  have hf : ∀ i, (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      (third (fifth o X) o i ≤ L + synt / 2 ↔
        synt / 2 ≤ shareTwo o X + 2 / 7 * shareOct o) := by
    intro i hi
    rw [hg i hi]
    constructor <;> intro h <;> linarith
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ↓reduceIte,
    hpy 0 (by norm_num), hpy 1 (by norm_num), hpy 6 (by norm_num), hpy 7 (by norm_num),
    hn 2 (by norm_num), hn 3 (by norm_num), hn 4 (by norm_num), hn 5 (by norm_num),
    hf 8 (by norm_num), hf 9 (by norm_num), hf 10 (by norm_num), hf 11 (by norm_num)]
  split_ifs <;> norm_num

/-- **The region of eight good 3rds.** With no 5th wider than pure, eight 3rds lie within
half a syntonic comma of pure exactly when each gap's share, with two sevenths of the
octaves' share, is at least half a syntonic comma. -/
theorem eight_good_region (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X) :
    ((range 12).filter fun i => third (fifth o X) o i ≤ L + synt / 2).card = 8 ↔
      synt / 2 ≤ shareOne o X + 2 / 7 * shareOct o ∧
        synt / 2 ≤ shareTwo o X + 2 / 7 * shareOct o := by
  rw [good_count_shares o X h1 h2]
  by_cases a : synt / 2 ≤ shareOne o X + 2 / 7 * shareOct o <;>
    by_cases b : synt / 2 ≤ shareTwo o X + 2 / 7 * shareOct o <;> simp [a, b]

/-- **Eight good 3rds leave each octave at most a third of a schisma.** -/
theorem eight_good_octave (o X : ℝ) (h1 : 0 ≤ shareOne o X) (h2 : 0 ≤ shareTwo o X)
    (h8 : ((range 12).filter fun i => third (fifth o X) o i ≤ L + synt / 2).card = 8) :
    o ≤ 1 + schisma / 3 := by
  obtain ⟨a, b⟩ := (eight_good_region o X h1 h2).1 h8
  have hsum := shares_sum o X
  unfold schisma
  unfold shareOct at *
  linarith

/-- **At a third of a schisma, only Romantic Meantone has eight.** A circle with eight good
3rds on octaves a third of a schisma wide has the mean 3rd for its bridge. -/
theorem eight_good_top (X : ℝ) (h1 : 0 ≤ shareOne (1 + schisma / 3) X)
    (h2 : 0 ≤ shareTwo (1 + schisma / 3) X)
    (h8 : ((range 12).filter fun i =>
      third (fifth (1 + schisma / 3) X) (1 + schisma / 3) i ≤ L + synt / 2).card = 8) :
    X = mean3 := by
  obtain ⟨a, b⟩ := (eight_good_region _ X h1 h2).1 h8
  rw [shareOne_eq] at a
  rw [shareTwo_eq] at b
  rw [mean3_eq]
  unfold shareOct schisma pyth synt at *
  linarith

/-- **Romantic Meantone keeps its eight good 3rds up to a third of a schisma.** With the mean
3rd for its bridge and every octave stretched by `σ`, while no 5th is wider than pure, eight
3rds are within half a syntonic comma of pure exactly when `σ` is at most a third of a
schisma. The four across the first gap are the bridge, whatever the octave. -/
theorem meantone_eight_iff (σ : ℝ) (h : 5 * σ ≤ synt / 2 + schisma) :
    ((range 12).filter fun i =>
      third (fifth (1 + σ) mean3) (1 + σ) i ≤ L + synt / 2).card = 8 ↔ σ ≤ schisma / 3 := by
  have hs := synt_pos
  have h8 := eight_schisma_lt
  have e1 : shareOne (1 + σ) mean3 = synt / 2 - 2 * σ := by
    rw [shareOne_eq, mean3_eq]
    unfold synt
    ring
  have e2 : shareTwo (1 + σ) mean3 = synt / 2 + schisma - 5 * σ := by
    rw [shareTwo_eq, mean3_eq]
    unfold schisma pyth synt
    ring
  have e0 : shareOct (1 + σ) = 7 * σ := by
    unfold shareOct
    ring
  rw [eight_good_region _ _ (by rw [e1]; linarith) (by rw [e2]; linarith), e0, e1, e2]
  constructor
  · rintro ⟨-, b⟩
    linarith
  · intro hσ
    constructor <;> linarith

/-- **At a third of a schisma, Romantic Meantone's two gaps take alike.** -/
theorem meantone_balanced_iff (σ : ℝ) :
    shareOne (1 + σ) mean3 = shareTwo (1 + σ) mean3 ↔ σ = schisma / 3 := by
  rw [shareOne_eq, shareTwo_eq, mean3_eq]
  unfold schisma pyth synt
  constructor <;> intro h <;> linarith

/-- **Stretched further, Romantic Meantone meets Stretched Helmholtz.** The mean 3rd is the
Helmholtz bridge exactly when five octave stretches make half a syntonic comma and a
schisma. -/
theorem meantone_helmholtz (o : ℝ) :
    helmX o = mean3 ↔ 5 * (o - 1) = synt / 2 + schisma := by
  rw [mean3_eq]
  unfold helmX schisma pyth synt
  constructor <;> intro h <;> linarith

end HybridMean

end TuningLean
