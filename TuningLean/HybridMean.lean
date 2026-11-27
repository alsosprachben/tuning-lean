import Mathlib
import TuningLean.Chains

/-!
# The hybrid mean temperament

The hybrid mean (`HybridMeanNotes` in `path.py`, `hybridmean` and `hybridmeanpiano` in
`tunelib.py`) is two chains of pure 5ths, C G D A E B and F♯ C♯ G♯ D♯ A♯ F, joined by one
bridge third D–F♯ tuned to the **geometric mean** of two references: the pure third 5/4 and
the Pythagorean third 81/64. Every other interval is a pure 5th or an octave.

Pitches are in octaves (base-2 logarithms). Positions run along the circle of fifths from C,
`0, 1, …, 11`, and `o` is the octave (1 for pure octaves, more for stretched ones).

* `mean_minimax`, `mean3_between`: the geometric mean of two references is the one ratio
  whose larger error from them is least, and its error from each is the same: half the
  syntonic comma 81/80.
* `fifth_pure`, `fifth_gap1`, `fifth_gap2`, `fifth_sum`: in the circle, every fifth is pure
  except the two gap fifths B–F♯ and F–C, and the twelve close on seven octaves.
* `gaps_sum`: the two gaps together carry `12 P - 7 o`, the Pythagorean comma less the
  stretch of seven octaves, whatever the bridge.
* `mean_gaps`: with the mean bridge and pure octaves, the gaps are half a syntonic comma and
  half a syntonic comma plus a schisma: an even split of the comma to within one schisma.
* `third_pyth`, `third_bridge`, `third_gap2`: the four thirds inside a chain (C, G, F♯, C♯)
  are Pythagorean; the four crossing the bridge gap (D, A, E, B) all equal the bridge third
  exactly; the four crossing the other gap (G♯, D♯, A♯, F) are a schisma narrower.
* `thirds_sum`: in any closed circle of 12 fifths, the 12 thirds add up to 4 octaves, so
  their average is fixed (400 cents with pure octaves), and a temperament only chooses
  which thirds are good.
* `good_thirds_bound`, `at_most_eight`, `at_most_four`, `hm_eight`: with pure octaves and no
  fifth wider than pure, the thirds' improvements over the Pythagorean third always add up
  to four Pythagorean commas, so at most 4 thirds can be pure and at most 8 within half a
  syntonic comma of pure. The hybrid mean has exactly 8: two thirds of its thirds.
* `helm_gaps`, `helm_thirds`, `helmX_eq`, `helm_four`: Stretched Helmholtz is the same
  circle with the schismatic bridge 8192/6561: one tempered fifth, B–F♯, carrying the comma
  less seven octave stretches, and four thirds a schisma narrower than pure with pure
  octaves, widening by five stretches on a piano; the four reach the limit of pure thirds.
* `stretch_gaps`: with stretched octaves (the hybrid mean on a piano), the stretch takes two
  octaves' worth off the bridge gap and five off the other.
-/

open Real Finset

namespace TuningLean

namespace HybridMean

/-- A pure fifth, in octaves. -/
noncomputable def P : ℝ := logb 2 (3 / 2)

/-- A pure major third 5/4, in octaves. -/
noncomputable def L : ℝ := logb 2 (5 / 4)

/-- The Pythagorean comma. -/
noncomputable def pyth : ℝ := 12 * P - 7

/-- The syntonic comma: the Pythagorean third 81/64 less the pure third. -/
noncomputable def synt : ℝ := 4 * P - 2 - L

/-- The schisma: the Pythagorean comma less the syntonic comma. -/
noncomputable def schisma : ℝ := pyth - synt

/-- The mean third `√(5/4 · 81/64)`. -/
noncomputable def mean3 : ℝ := logb 2 (Real.sqrt (5 / 4 * (81 / 64)))

lemma logb_81_64 : logb 2 (81 / 64) = 4 * P - 2 := by
  rw [show (81 / 64 : ℝ) = (3 / 2) ^ 4 / 2 ^ 2 by norm_num,
    Real.logb_div (x := (3 / 2) ^ 4) (y := 2 ^ 2) (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold P; push_cast; ring

/-- The syntonic comma is 81/80. -/
theorem synt_eq : synt = logb 2 (81 / 80) := by
  rw [show (81 / 80 : ℝ) = (81 / 64) / (5 / 4) by norm_num,
    Real.logb_div (x := 81 / 64) (y := 5 / 4) (by norm_num) (by norm_num), logb_81_64]
  unfold synt L; ring

/-- The schisma is 32805/32768. -/
theorem schisma_eq : schisma = logb 2 (32805 / 32768) := by
  rw [show (32805 / 32768 : ℝ) = (3 / 2) ^ 8 * (5 / 4) / 2 ^ 5 by norm_num,
    Real.logb_div (x := (3 / 2) ^ 8 * (5 / 4)) (y := 2 ^ 5) (by norm_num) (by norm_num),
    Real.logb_mul (x := (3 / 2) ^ 8) (y := 5 / 4) (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold schisma pyth synt P L; push_cast; ring

lemma synt_pos : 0 < synt := by
  rw [synt_eq]; exact Real.logb_pos (by norm_num) (by norm_num)

lemma schisma_pos : 0 < schisma := by
  rw [schisma_eq]; exact Real.logb_pos (by norm_num) (by norm_num)

/-- The mean third lies halfway between the pure and the Pythagorean third. -/
lemma mean3_eq : mean3 = (L + (4 * P - 2)) / 2 := by
  rw [← logb_81_64]
  unfold mean3 L Real.logb
  rw [Real.log_sqrt (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  ring

/-! ## The mean of two references -/

/-- **The mean is the best compromise between two references.** For references `a ≤ b`, no
`x` has both errors below `(b - a) / 2`, and the larger error is exactly `(b - a) / 2` only
at the mean `(a + b) / 2`. -/
theorem mean_minimax {a b x : ℝ} (hab : a ≤ b) :
    (b - a) / 2 ≤ max |x - a| |x - b| ∧
      (max |x - a| |x - b| = (b - a) / 2 ↔ x = (a + b) / 2) := by
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases le_total x ((a + b) / 2) with h | h
    · exact le_max_of_le_right (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
    · exact le_max_of_le_left (le_trans (by linarith) (le_abs_self _))
  · have h1 := (abs_le.1 (h ▸ le_max_left _ _ : |x - a| ≤ (b - a) / 2)).2
    have h2 := (abs_le.1 (h ▸ le_max_right _ _ : |x - b| ≤ (b - a) / 2)).1
    linarith
  · subst h
    rw [show (a + b) / 2 - a = (b - a) / 2 by ring, show (a + b) / 2 - b = -((b - a) / 2) by ring,
      abs_neg, abs_of_nonneg (by linarith), max_self]

/-- **The mean third is half a syntonic comma from each reference**: wider than 5/4 and
narrower than 81/64 by the same amount. -/
theorem mean3_between : mean3 - L = synt / 2 ∧ (4 * P - 2) - mean3 = synt / 2 := by
  rw [mean3_eq]; unfold synt; constructor <;> ring

/-! ## The circle of fifths -/

/-- Positions along the circle of fifths from C, with octave `o` and bridge third `X`:
chain one C G D A E B by pure fifths; F♯ the bridge `X` above D, raised two octaves into
its place on the circle; chain two F♯ C♯ G♯ D♯ A♯ F by pure fifths; and C again, seven
octaves up. -/
noncomputable def pos (o X : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 5 then k * P else if k ≤ 11 then 2 * P + X + 2 * o + (k - 6 : ℕ) * P else 7 * o

/-- The fifth from position `k` to `k + 1`. -/
noncomputable def fifth (o X : ℝ) (k : ℕ) : ℝ := pos o X (k + 1) - pos o X k

set_option linter.unusedTactic false in
/-- Every fifth inside a chain is pure. -/
theorem fifth_pure (o X : ℝ) {k : ℕ} (hk : k < 12) (h5 : k ≠ 5) (h11 : k ≠ 11) :
    fifth o X k = P := by
  interval_cases k <;> first | omega | (norm_num [fifth, pos] <;> ring)

/-- The bridge gap B–F♯. -/
theorem fifth_gap1 (o X : ℝ) : fifth o X 5 = X + 2 * o - 3 * P := by
  norm_num [fifth, pos]; ring

/-- The other gap F–C. -/
theorem fifth_gap2 (o X : ℝ) : fifth o X 11 = 5 * o - 7 * P - X := by
  norm_num [fifth, pos]; ring

/-- The twelve fifths close on seven octaves. -/
theorem fifth_sum (o X : ℝ) : ∑ k ∈ range 12, fifth o X k = 7 * o := by
  unfold fifth
  rw [Finset.sum_range_sub (pos o X)]
  norm_num [pos]

/-- **The comma is in the two gaps.** Their shortfalls from pure add up to the Pythagorean
comma less seven octave stretches, whatever the bridge. -/
theorem gaps_sum (o X : ℝ) : (P - fifth o X 5) + (P - fifth o X 11) = 12 * P - 7 * o := by
  rw [fifth_gap1, fifth_gap2]; ring

/-- With pure octaves, the gaps carry exactly the Pythagorean comma. -/
theorem gaps_sum_pure (X : ℝ) : (P - fifth 1 X 5) + (P - fifth 1 X 11) = pyth := by
  rw [gaps_sum]; unfold pyth; ring

/-- **The mean bridge splits the comma evenly, to within a schisma.** With pure octaves, the
bridge gap is half a syntonic comma narrow and the other half a syntonic comma plus a
schisma, so they differ by exactly one schisma. -/
theorem mean_gaps :
    P - fifth 1 mean3 5 = synt / 2 ∧ P - fifth 1 mean3 11 = synt / 2 + schisma := by
  rw [fifth_gap1, fifth_gap2, mean3_eq]
  unfold schisma pyth synt
  constructor <;> ring

/-- An exactly even split needs a bridge half a schisma narrower than the mean. -/
theorem even_split (X : ℝ) :
    P - fifth 1 X 5 = P - fifth 1 X 11 ↔ X = mean3 - schisma / 2 := by
  rw [fifth_gap1, fifth_gap2, mean3_eq]
  unfold schisma pyth synt
  constructor <;> intro h <;> linarith

/-! ## The thirds -/

/-- The major third from position `i`: four fifths less two octaves. -/
noncomputable def third (f : ℕ → ℝ) (o : ℝ) (i : ℕ) : ℝ :=
  f (i % 12) + f ((i + 1) % 12) + f ((i + 2) % 12) + f ((i + 3) % 12) - 2 * o

/-- **Twelve thirds span four octaves.** In any closed circle of 12 fifths on octave `o`,
the 12 major thirds add up to `4 o`: their average is `o / 3` (400 cents with pure octaves),
so a temperament can only choose which thirds are good. -/
theorem thirds_sum (f : ℕ → ℝ) (o : ℝ) (hclose : ∑ i ∈ range 12, f i = 7 * o) :
    ∑ i ∈ range 12, third f o i = 4 * o := by
  have h : ∀ k, ∑ i ∈ range 12, f ((i + k) % 12) = 7 * o := fun k => by
    rw [Chains.sum_rot (a := 12) f (by norm_num) k, hclose]
  have h0 := h 0
  simp only [add_zero] at h0
  simp only [third, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, h 1, h 2, h 3,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- The hybrid mean's thirds add up to four octaves. -/
theorem hm_thirds_sum (o X : ℝ) : ∑ i ∈ range 12, third (fifth o X) o i = 4 * o :=
  thirds_sum _ o (fifth_sum o X)

set_option linter.unusedTactic false in
/-- The four thirds inside a chain (C, G, F♯, C♯) are Pythagorean. -/
theorem third_pyth (o X : ℝ) {i : ℕ} (hi : i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) :
    third (fifth o X) o i = 4 * P - 2 * o := by
  rcases hi with rfl | rfl | rfl | rfl <;> (norm_num [third, fifth, pos] <;> ring)

/-- **The four thirds crossing the bridge gap (D, A, E, B) all equal the bridge third.** -/
theorem third_bridge (o X : ℝ) {i : ℕ} (hi : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) :
    third (fifth o X) o i = X := by
  rcases hi with rfl | rfl | rfl | rfl <;> (norm_num [third, fifth, pos]; ring)

/-- The four thirds crossing the other gap (G♯, D♯, A♯, F). -/
theorem third_gap2 (o X : ℝ) {i : ℕ} (hi : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) :
    third (fifth o X) o i = 3 * o - 4 * P - X := by
  rcases hi with rfl | rfl | rfl | rfl <;> (norm_num [third, fifth, pos]; ring)

/-- **The hybrid mean's thirds, with pure octaves**: four Pythagorean (a syntonic comma
wide), four exactly the mean third (half a syntonic comma wide), and four a schisma
narrower than the mean. -/
theorem hm_thirds :
    (∀ i, (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) → third (fifth 1 mean3) 1 i = L + synt) ∧
    (∀ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) → third (fifth 1 mean3) 1 i = L + synt / 2) ∧
    (∀ i, (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      third (fifth 1 mean3) 1 i = L + synt / 2 - schisma) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [third_pyth 1 mean3 hi]; unfold synt; ring
  · rw [third_bridge 1 mean3 hi, mean3_eq]; unfold synt; ring
  · rw [third_gap2 1 mean3 hi, mean3_eq]; unfold schisma pyth synt; ring

/-! ## On a piano -/

/-- **Stretched octaves ease both gaps.** With the mean bridge and octave `o`, each
octave's stretch `o - 1` is taken twice off the bridge gap and five times off the other:
seven octave stretches in all, the circle of fifths spanning seven octaves. -/
theorem stretch_gaps (o : ℝ) :
    P - fifth o mean3 5 = synt / 2 - 2 * (o - 1) ∧
      P - fifth o mean3 11 = synt / 2 + schisma - 5 * (o - 1) := by
  rw [fifth_gap1, fifth_gap2, mean3_eq]
  unfold schisma pyth synt
  constructor <;> ring

/-! ## How many thirds can be good -/

/-- **The thirds share a fixed budget.** In a closed circle of 12 fifths with pure octaves and
no fifth wider than pure, the thirds within `t` of pure (or narrower) number `k` with
`k (synt - t) ≤ 4 pyth`: each third improves on the Pythagorean third by the shortfalls of
its four fifths, and those improvements always add up to four Pythagorean commas. -/
theorem good_thirds_bound (f : ℕ → ℝ) (t : ℝ) (hclose : ∑ i ∈ range 12, f i = 7)
    (hnarrow : ∀ i < 12, f i ≤ P) :
    (((range 12).filter fun i => third f 1 i ≤ L + t).card : ℝ) * (synt - t) ≤ 4 * pyth := by
  classical
  have hnn : ∀ i ∈ range 12, 0 ≤ 4 * P - 2 - third f 1 i := by
    intro i _
    have h := fun j => hnarrow (j % 12) (Nat.mod_lt _ (by norm_num))
    unfold third
    linarith [h i, h (i + 1), h (i + 2), h (i + 3)]
  have htot : ∑ i ∈ range 12, (4 * P - 2 - third f 1 i) = 4 * pyth := by
    rw [Finset.sum_sub_distrib, thirds_sum f 1 (by rw [hclose]; ring)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold pyth; push_cast; ring
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun i => third f 1 i ≤ L + t) (range 12)) (fun i hi _ => hnn i hi)
  have hcard := Finset.card_nsmul_le_sum ((range 12).filter fun i => third f 1 i ≤ L + t)
    (fun i => 4 * P - 2 - third f 1 i) (synt - t) (by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      unfold synt; linarith)
  rw [nsmul_eq_mul] at hcard
  linarith

/-- Nine thirds of half a syntonic comma exceed four Pythagorean commas: `8 pyth < 9 synt`. -/
lemma eight_pyth_lt : 8 * pyth < 9 * synt := by
  have h : 9 * synt - 8 * pyth = logb 2 (2 ^ 116 / (3 ^ 60 * 5 ^ 9)) := by
    rw [show (2 ^ 116 / (3 ^ 60 * 5 ^ 9) : ℝ) = 2 ^ 38 / ((3 / 2) ^ 60 * (5 / 4) ^ 9) by norm_num,
      Real.logb_div (x := 2 ^ 38) (y := (3 / 2) ^ 60 * (5 / 4) ^ 9) (by norm_num) (by norm_num),
      Real.logb_mul (x := (3 / 2) ^ 60) (y := (5 / 4) ^ 9) (by norm_num) (by norm_num),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    unfold synt pyth P L; push_cast; ring
  have : 0 < logb 2 (2 ^ 116 / (3 ^ 60 * 5 ^ 9)) :=
    Real.logb_pos (by norm_num) (by norm_num)
  linarith

/-- Five pure thirds exceed four Pythagorean commas: `4 pyth < 5 synt`. -/
lemma four_pyth_lt : 4 * pyth < 5 * synt := by
  have h : 5 * synt - 4 * pyth = logb 2 (2 ^ 56 / (3 ^ 28 * 5 ^ 5)) := by
    rw [show (2 ^ 56 / (3 ^ 28 * 5 ^ 5) : ℝ) = 2 ^ 18 / ((3 / 2) ^ 28 * (5 / 4) ^ 5) by norm_num,
      Real.logb_div (x := 2 ^ 18) (y := (3 / 2) ^ 28 * (5 / 4) ^ 5) (by norm_num) (by norm_num),
      Real.logb_mul (x := (3 / 2) ^ 28) (y := (5 / 4) ^ 5) (by norm_num) (by norm_num),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    unfold synt pyth P L; push_cast; ring
  have : 0 < logb 2 (2 ^ 56 / (3 ^ 28 * 5 ^ 5)) :=
    Real.logb_pos (by norm_num) (by norm_num)
  linarith

/-- **At most 8 good thirds.** With pure octaves and no fifth wider than pure, at most 8 of
the 12 thirds lie within half a syntonic comma of pure: two thirds of them, never more. -/
theorem at_most_eight (f : ℕ → ℝ) (hclose : ∑ i ∈ range 12, f i = 7)
    (hnarrow : ∀ i < 12, f i ≤ P) :
    ((range 12).filter fun i => third f 1 i ≤ L + synt / 2).card ≤ 8 := by
  classical
  by_contra h
  have h9 : (9 : ℝ) ≤ ((range 12).filter fun i => third f 1 i ≤ L + synt / 2).card := by
    exact_mod_cast (by omega : 9 ≤ ((range 12).filter fun i => third f 1 i ≤ L + synt / 2).card)
  have hb := good_thirds_bound f (synt / 2) hclose hnarrow
  nlinarith [eight_pyth_lt, synt_pos]

/-- **At most 4 pure thirds.** With pure octaves and no fifth wider than pure, at most 4 of
the 12 thirds are pure or narrower. -/
theorem at_most_four (f : ℕ → ℝ) (hclose : ∑ i ∈ range 12, f i = 7)
    (hnarrow : ∀ i < 12, f i ≤ P) :
    ((range 12).filter fun i => third f 1 i ≤ L).card ≤ 4 := by
  classical
  by_contra h
  have h5 : (5 : ℝ) ≤ ((range 12).filter fun i => third f 1 i ≤ L).card := by
    exact_mod_cast (by omega : 5 ≤ ((range 12).filter fun i => third f 1 i ≤ L).card)
  have hb := good_thirds_bound f 0 hclose (by simpa using hnarrow)
  simp only [add_zero, sub_zero] at hb
  nlinarith [four_pyth_lt, synt_pos]

/-- No fifth of the hybrid mean is wider than pure. -/
lemma hm_narrow : ∀ i < 12, fifth 1 mean3 i ≤ P := by
  intro i hi
  obtain ⟨h1, h2⟩ := mean_gaps
  by_cases h5 : i = 5
  · subst h5; linarith [synt_pos]
  by_cases h11 : i = 11
  · subst h11; linarith [synt_pos, schisma_pos]
  rw [fifth_pure 1 mean3 hi h5 h11]

/-- **The hybrid mean reaches the limit**: exactly 8 of its thirds lie within half a
syntonic comma of pure, the most any 12 note tuning with pure octaves and no wide fifth
can have. -/
theorem hm_eight :
    ((range 12).filter fun i => third (fifth 1 mean3) 1 i ≤ L + synt / 2).card = 8 := by
  classical
  apply le_antisymm (at_most_eight _ (by rw [fifth_sum]; ring) hm_narrow)
  obtain ⟨-, hb, hg⟩ := hm_thirds
  have hsub : ({2, 3, 4, 5, 8, 9, 10, 11} : Finset ℕ) ⊆
      (range 12).filter fun i => third (fifth 1 mean3) 1 i ≤ L + synt / 2 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    by_cases hlow : i ≤ 5
    · rw [hb i (by omega)]
    · rw [hg i (by omega)]; linarith [schisma_pos]
  exact le_trans (by decide) (Finset.card_le_card hsub)

/-! ## Stretched Helmholtz: the schismatic bridge -/

/-- The schismatic third, five octaves less eight fifths (a Pythagorean diminished 4th,
8192/6561 with pure octaves). As the bridge, it makes the F–C gap pure, so the circle is one
chain of eleven pure fifths, F♯ to B, folded by octaves: Stretched Helmholtz. -/
noncomputable def helmX (o : ℝ) : ℝ := 5 * o - 8 * P

/-- **Stretched Helmholtz has one tempered fifth.** With the schismatic bridge, F–C is pure
and B–F♯ carries the Pythagorean comma less seven octave stretches. -/
theorem helm_gaps (o : ℝ) :
    fifth o (helmX o) 11 = P ∧ P - fifth o (helmX o) 5 = pyth - 7 * (o - 1) := by
  rw [fifth_gap1, fifth_gap2]; unfold helmX pyth; constructor <;> ring

/-- **Helmholtz's schismatic thirds.** The four thirds on D, A, E, B are a schisma narrower
than pure with pure octaves, and widen by five octave stretches on a piano; the other eight
are Pythagorean. -/
theorem helm_thirds (o : ℝ) :
    (∀ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
      third (fifth o (helmX o)) o i = L - schisma + 5 * (o - 1)) ∧
    (∀ i, (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      third (fifth o (helmX o)) o i = 4 * P - 2 * o) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [third_bridge o _ hi]; unfold helmX schisma pyth synt; ring
  · by_cases h : i ≤ 7
    · exact third_pyth o _ (by omega)
    · rw [third_gap2 o _ (by omega)]; unfold helmX; ring

/-- The schismatic third is 8192/6561. -/
theorem helmX_eq : helmX 1 = logb 2 (8192 / 6561) := by
  rw [show (8192 / 6561 : ℝ) = 2 ^ 5 / (3 / 2) ^ 8 by norm_num,
    Real.logb_div (x := 2 ^ 5) (y := (3 / 2) ^ 8) (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold helmX P; push_cast; ring

/-- **With pure octaves, Stretched Helmholtz reaches the limit of four pure thirds**: its four
schismatic thirds are at most pure, the most any 12 note tuning with pure octaves and no
wide fifth can have. -/
theorem helm_four :
    ((range 12).filter fun i => third (fifth 1 (helmX 1)) 1 i ≤ L).card = 4 := by
  classical
  have hnarrow : ∀ i < 12, fifth 1 (helmX 1) i ≤ P := by
    intro i hi
    obtain ⟨h11, h5⟩ := helm_gaps 1
    by_cases hi5 : i = 5
    · subst hi5
      have : 0 < pyth := by have := synt_pos; have := schisma_pos; unfold schisma at *; linarith
      linarith
    by_cases hi11 : i = 11
    · subst hi11; exact h11.le
    rw [fifth_pure 1 _ hi hi5 hi11]
  apply le_antisymm (at_most_four _ (by rw [fifth_sum]; ring) hnarrow)
  obtain ⟨hs, -⟩ := helm_thirds 1
  have hsub : ({2, 3, 4, 5} : Finset ℕ) ⊆
      (range 12).filter fun i => third (fifth 1 (helmX 1)) 1 i ≤ L := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [hs i hi]; linarith [schisma_pos]
  exact le_trans (by decide) (Finset.card_le_card hsub)

end HybridMean

end TuningLean
