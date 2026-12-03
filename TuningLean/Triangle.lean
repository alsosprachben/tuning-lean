import Mathlib
import TuningLean.EqualPythagorean
import TuningLean.Baroque
import TuningLean.HomeKey

/-!
# The comma triangle

In the hybrid circle of `HybridMean.lean` (two chains of pure 5ths, a bridge 3rd `X`, and an
octave `o`), the Pythagorean comma has three bearers: the seven octaves, the gap 5th B–F♯,
and the gap 5th F–C. Their shares always add up to the comma. So the circles with no octave
narrower than pure and no 5th wider than pure form a triangle, and a circle's three shares
are its place in it.

The corner where the octaves take the whole comma is Equal Pythagorean Temperament, with no
color. The side opposite is the side of pure octaves, where the two gap 5ths divide the
comma between them. Its ends are Stretched Helmholtz and the same circle a tritone away,
each with the whole comma on one 5th. Baroque Clavitone stands a schisma from the first end,
and Romantic Meantone half a schisma from the middle.

* `shares_sum`: the three shares add up to the Pythagorean comma, whatever the octave and
  the bridge.
* `shares_nonneg_iff`: no share is negative exactly when no octave is narrower than pure and
  no 5th is wider than pure.
* `shares_unique`: every division of the comma into three shares is that of exactly one
  octave and bridge.
* `corner_oct`, `corner_one`, `corner_two`, `corner_two_mirror`: the three corners, each
  with the whole comma in one share. The corner of the second gap is the corner of the first,
  a tritone away.
* `barycentric`: every circle is the three corners weighed by its three shares.
* `mirror_shares`: a tritone away, the two gap 5ths change places.
* `apexO_eq`, `no_color_iff`, `thirds_alike_iff`: the corner of the octaves has the octave of
  Equal Pythagorean Temperament. It is the one circle whose twelve 5ths are all pure, and
  the one whose twelve 3rds are all alike.
* `thirds_of_shares`: the color of a circle, from its shares. The four 3rds that cross a gap
  are narrower than the four inside a chain by exactly that gap's share.
* `baroque_shares`, `meantone_shares`, `meantone_halfway`, `middle_iff`: Baroque Clavitone
  and Romantic Meantone on the side of pure octaves. Romantic Meantone is exactly halfway
  from Baroque Clavitone to the second corner.
* `eight_good_iff_shares`: on that side, eight 3rds lie within half a syntonic comma of pure
  exactly when each gap 5th takes at least half a syntonic comma.
* `helmholtz_side`, `helmholtz_apex`: Stretched Helmholtz, on any octave, is the side from
  the first corner to the corner of the octaves, and at the Equal Pythagorean octave it is
  Equal Pythagorean.
* `stretch_shares`: with the bridge held and the octaves stretched, of every seven parts the
  octaves take, two come off the first gap and five off the second.
* `not_collinear`: Baroque Clavitone, Romantic Meantone and Equal Pythagorean are not in a
  line.

The octave here is one size for the whole keyboard, folded as in `HybridMean.pos`. A tuning
sequence across a piano spreads its octave stretches by its own route (`Routes.lean`), and
`TriangleRoutes.lean` places the three sequences. The amount of a circle's color, and how it
is spread, is in `Color.lean`.
-/

open Real Finset

namespace TuningLean

namespace HybridMean

/-! ## The three shares -/

/-- The share of the comma the octaves take: seven octave stretches. -/
noncomputable def shareOct (o : ℝ) : ℝ := 7 * (o - 1)

/-- The share of the comma the gap 5th B–F♯ takes: how far it is narrow of pure. -/
noncomputable def shareOne (o X : ℝ) : ℝ := P - fifth o X 5

/-- The share of the comma the gap 5th F–C takes. -/
noncomputable def shareTwo (o X : ℝ) : ℝ := P - fifth o X 11

/-- The first gap's share is how far the bridge is narrow of the Pythagorean 3rd. -/
theorem shareOne_eq (o X : ℝ) : shareOne o X = 4 * P - 2 * o - X := by
  unfold shareOne; rw [fifth_gap1]; ring

/-- The second gap's share is how far the bridge is wide of the schismatic 3rd. -/
theorem shareTwo_eq (o X : ℝ) : shareTwo o X = X - (5 * o - 8 * P) := by
  unfold shareTwo; rw [fifth_gap2]; ring

/-- The Pythagorean comma is positive. -/
lemma pyth_pos : 0 < pyth := by
  have h1 := synt_pos
  have h2 := schisma_pos
  unfold schisma at h2
  linarith

/-- **The three shares add up to the comma**, whatever the octave and the bridge. -/
theorem shares_sum (o X : ℝ) : shareOct o + shareOne o X + shareTwo o X = pyth := by
  rw [shareOne_eq, shareTwo_eq]; unfold shareOct pyth; ring

/-- **The triangle.** No share is negative exactly when no octave is narrower than pure and
no 5th of the circle is wider than pure. -/
theorem shares_nonneg_iff (o X : ℝ) :
    (0 ≤ shareOct o ∧ 0 ≤ shareOne o X ∧ 0 ≤ shareTwo o X) ↔
      (1 ≤ o ∧ ∀ k < 12, fifth o X k ≤ P) := by
  rw [narrow_iff, shareOne_eq, shareTwo_eq]
  unfold shareOct
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- **Every division of the comma is one circle.** For shares `a`, `g₁`, `g₂` that add up to
the comma, exactly one octave and one bridge have those shares. -/
theorem shares_unique {a g₁ g₂ : ℝ} (h : a + g₁ + g₂ = pyth) (o X : ℝ) :
    (shareOct o = a ∧ shareOne o X = g₁ ∧ shareTwo o X = g₂) ↔
      (o = 1 + a / 7 ∧ X = 4 * P - 2 * (1 + a / 7) - g₁) := by
  rw [shareOne_eq, shareTwo_eq]
  unfold shareOct
  unfold pyth at h
  constructor
  · rintro ⟨h1, h2, h3⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, by ring, by linarith⟩

/-! ## The corners -/

/-- The octave that takes the whole comma. -/
noncomputable def apexO : ℝ := 12 * P / 7

/-- The bridge at that corner: a third of that octave. -/
noncomputable def apexX : ℝ := 4 * P / 7

/-- **The corner of the octaves**: the octaves take the whole comma, and both gaps none. -/
theorem corner_oct :
    shareOct apexO = pyth ∧ shareOne apexO apexX = 0 ∧ shareTwo apexO apexX = 0 := by
  rw [shareOne_eq, shareTwo_eq]; unfold shareOct apexO apexX pyth
  refine ⟨by ring, by ring, by ring⟩

/-- **The corner of the first gap**: pure octaves and the schismatic bridge, Stretched
Helmholtz with pure octaves. The 5th B–F♯ takes the whole comma. -/
theorem corner_one :
    shareOct 1 = 0 ∧ shareOne 1 (helmX 1) = pyth ∧ shareTwo 1 (helmX 1) = 0 := by
  rw [shareOne_eq, shareTwo_eq]; unfold shareOct helmX pyth
  refine ⟨by ring, by ring, by ring⟩

/-- **The corner of the second gap**: pure octaves and the Pythagorean bridge. The 5th F–C
takes the whole comma. -/
theorem corner_two :
    shareOct 1 = 0 ∧ shareOne 1 (4 * P - 2) = 0 ∧ shareTwo 1 (4 * P - 2) = pyth := by
  rw [shareOne_eq, shareTwo_eq]; unfold shareOct pyth
  refine ⟨by ring, by ring, by ring⟩

/-- The second corner is the first, a tritone away: the Pythagorean bridge is the mirror of
the schismatic bridge. -/
theorem corner_two_mirror : mirror 1 (helmX 1) = 4 * P - 2 := by
  unfold mirror helmX; ring

/-- **A tritone away, the two gaps change places.** -/
theorem mirror_shares (o X : ℝ) :
    shareOne o (mirror o X) = shareTwo o X ∧ shareTwo o (mirror o X) = shareOne o X := by
  simp only [shareOne_eq, shareTwo_eq]; unfold mirror; constructor <;> ring

/-- **The shares are the weights of the corners.** Every circle is the three corners weighed
by its three shares of the comma: both its octave and its bridge. -/
theorem barycentric (o X : ℝ) :
    pyth * o = shareOct o * apexO + shareOne o X * 1 + shareTwo o X * 1 ∧
      pyth * X =
        shareOct o * apexX + shareOne o X * helmX 1 + shareTwo o X * (4 * P - 2) := by
  rw [shareOne_eq, shareTwo_eq]; unfold shareOct apexO apexX helmX pyth
  constructor <;> ring

/-! ## The corner of the octaves: no color -/

/-- **The corner of the octaves is Equal Pythagorean**: its octave is the octave `2s` of
`EqualPythagorean.lean`, whose stretch `s` is the seventh root of the comma. -/
theorem apexO_eq : apexO = logb 2 (2 * stretch) := by
  have h := congrArg (logb 2) two_stretch_pow_seven
  rw [Real.logb_pow, show (3 ^ 12 / 2 ^ 12 : ℝ) = (3 / 2) ^ 12 by norm_num, Real.logb_pow] at h
  push_cast at h
  unfold apexO P
  linarith

/-- **No tempered 5th, exactly at the corner of the octaves.** The twelve 5ths are all pure
exactly when the octave and the bridge are those of that corner. -/
theorem no_color_iff (o X : ℝ) : (∀ k < 12, fifth o X k = P) ↔ o = apexO ∧ X = apexX := by
  constructor
  · intro h
    have h5 := h 5 (by norm_num)
    have h11 := h 11 (by norm_num)
    rw [fifth_gap1] at h5
    rw [fifth_gap2] at h11
    unfold apexO apexX
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ k hk
    by_cases h5 : k = 5
    · subst h5; rw [fifth_gap1]; unfold apexO apexX; ring
    by_cases h11 : k = 11
    · subst h11; rw [fifth_gap2]; unfold apexO apexX; ring
    exact fifth_pure _ _ hk h5 h11

/-- **No color, exactly at the corner of the octaves.** The twelve 3rds are all alike exactly
there. -/
theorem thirds_alike_iff (o X : ℝ) :
    (∀ i < 12, ∀ j < 12, third (fifth o X) o i = third (fifth o X) o j) ↔
      o = apexO ∧ X = apexX := by
  constructor
  · intro h
    have h1 := h 0 (by norm_num) 2 (by norm_num)
    have h2 := h 0 (by norm_num) 8 (by norm_num)
    rw [third_pyth o X (i := 0) (by norm_num), third_bridge o X (i := 2) (by norm_num)] at h1
    rw [third_pyth o X (i := 0) (by norm_num), third_gap2 o X (i := 8) (by norm_num)] at h2
    unfold apexO apexX
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ i hi j hj
    have key : ∀ i < 12, third (fifth apexO apexX) apexO i = apexX := by
      intro i hi
      by_cases h1 : i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7
      · rw [third_pyth _ _ h1]; unfold apexO apexX; ring
      by_cases h2 : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5
      · rw [third_bridge _ _ h2]
      · rw [third_gap2 _ _ (by omega)]; unfold apexO apexX; ring
    rw [key i hi, key j hj]

/-- **The color of a circle, from its shares.** The four 3rds inside a chain are Pythagorean
less two octave stretches. The four that cross a gap are narrower than those by exactly that
gap's share of the comma. -/
theorem thirds_of_shares (o X : ℝ) :
    (∀ i, (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) →
      third (fifth o X) o i = L + synt - 2 / 7 * shareOct o) ∧
    (∀ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
      third (fifth o X) o i = L + synt - 2 / 7 * shareOct o - shareOne o X) ∧
    (∀ i, (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      third (fifth o X) o i = L + synt - 2 / 7 * shareOct o - shareTwo o X) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [third_pyth o X hi]; unfold shareOct synt; ring
  · rw [third_bridge o X hi, shareOne_eq]; unfold shareOct synt; ring
  · rw [third_gap2 o X hi, shareTwo_eq]; unfold shareOct synt; ring

/-! ## The side of pure octaves -/

/-- **Baroque Clavitone** stands on the side of pure octaves, a schisma from the first
corner: the first gap takes a syntonic comma and the second a schisma. -/
theorem baroque_shares : shareOct 1 = 0 ∧ shareOne 1 L = synt ∧ shareTwo 1 L = schisma := by
  refine ⟨by unfold shareOct; ring, ?_, ?_⟩
  · unfold shareOne; exact bq_gaps.1
  · unfold shareTwo; exact bq_gaps.2

/-- **Romantic Meantone** stands on the same side: the first gap takes half a syntonic comma
and the second half a syntonic comma and a schisma. -/
theorem meantone_shares :
    shareOct 1 = 0 ∧ shareOne 1 mean3 = synt / 2 ∧ shareTwo 1 mean3 = synt / 2 + schisma := by
  refine ⟨by unfold shareOct; ring, ?_, ?_⟩
  · unfold shareOne; exact mean_gaps.1
  · unfold shareTwo; exact mean_gaps.2

/-- **Romantic Meantone is halfway from Baroque Clavitone to the second corner.** -/
theorem meantone_halfway :
    shareOne 1 mean3 = (shareOne 1 L + shareOne 1 (4 * P - 2)) / 2 ∧
      shareTwo 1 mean3 = (shareTwo 1 L + shareTwo 1 (4 * P - 2)) / 2 := by
  simp only [shareOne_eq, shareTwo_eq, mean3_eq]; constructor <;> ring

/-- The middle of the side, where the two gaps take alike, is half a schisma below the mean
3rd. -/
theorem middle_iff (X : ℝ) : shareOne 1 X = shareTwo 1 X ↔ X = mean3 - schisma / 2 := by
  unfold shareOne shareTwo; exact even_split X

/-- **Eight good 3rds: each gap takes at least half a syntonic comma.** With pure octaves,
eight 3rds lie within half a syntonic comma of pure exactly when neither gap 5th takes less
than half a syntonic comma. -/
theorem eight_good_iff_shares (X : ℝ) :
    ((range 12).filter fun i => third (fifth 1 X) 1 i ≤ L + synt / 2).card = 8 ↔
      synt / 2 ≤ shareOne 1 X ∧ synt / 2 ≤ shareTwo 1 X := by
  rw [eight_good_iff, shareOne_eq, shareTwo_eq, mean3_eq]
  unfold schisma pyth synt
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Off the side of pure octaves -/

/-- **Stretched Helmholtz is a side of the triangle.** Whatever its octave, the gap F–C takes
nothing, and the gap B–F♯ takes what the octaves leave. -/
theorem helmholtz_side (o : ℝ) :
    shareTwo o (helmX o) = 0 ∧ shareOne o (helmX o) = pyth - shareOct o := by
  rw [shareOne_eq, shareTwo_eq]; unfold shareOct helmX pyth; constructor <;> ring

/-- At the Equal Pythagorean octave, Stretched Helmholtz is the corner of the octaves. -/
theorem helmholtz_apex : helmX apexO = apexX := by
  unfold helmX apexO apexX; ring

/-- **Holding the bridge and stretching the octaves.** Of every seven parts the octaves take,
two come off the first gap and five off the second. -/
theorem stretch_shares (o X : ℝ) :
    shareOne o X = shareOne 1 X - 2 / 7 * shareOct o ∧
      shareTwo o X = shareTwo 1 X - 5 / 7 * shareOct o := by
  simp only [shareOne_eq, shareTwo_eq]; unfold shareOct; constructor <;> ring

/-! ## Three temperaments, not in a line -/

/-- **Baroque Clavitone, Romantic Meantone and Equal Pythagorean are not in a line.** No line
in the plane of octave and bridge passes through all three. -/
theorem not_collinear {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hB : a * 1 + b * L = c)
    (hM : a * 1 + b * mean3 = c) (hE : a * apexO + b * apexX = c) : False := by
  have hs := synt_pos
  have hp := pyth_pos
  have hm : mean3 - L = synt / 2 := mean3_between.1
  have hb : b = 0 := by
    have h : b * (mean3 - L) = 0 := by linear_combination hM - hB
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · linarith
  subst hb
  have ha : a ≠ 0 := by
    rcases hab with h | h
    · exact h
    · exact absurd rfl h
  have h1 : a * (apexO - 1) = 0 := by linear_combination hE - hB
  have h2 : apexO - 1 = pyth / 7 := by unfold apexO pyth; ring
  rcases mul_eq_zero.1 h1 with h | h
  · exact ha h
  · linarith

end HybridMean

end TuningLean
