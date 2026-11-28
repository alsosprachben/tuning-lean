import Mathlib
import TuningLean.HybridMean

/-!
# The home key of a hybrid circle

In the hybrid circle of `HybridMean.lean` (two chains of pure fifths, a bridge third `X` from
position 2 to position 6, gap fifths at positions 5 and 11), which key does the tuning serve,
and what does the bridge size choose?

Put a key's tonic at position `p`. Its major chords I, IV, V have roots at `p`, `p - 1`,
`p + 1`. A major chord on root `r` is the fifth `r` and the major third `r`. A minor chord on
root `r` is the fifth `r` and the major third `r - 3` (the third of its relative major, which
lies between the chord's third and its fifth). So the minor chords ii, iii, vi have roots at
`p + 2`, `p + 4`, `p + 3`, and their major thirds are those of IV, V, I.

* `home_key`: with the tonic at position 3, the fifths of I, IV, V, iii, vi are pure, and all
  six chords have the major third `X`. Only the fifth of ii is tempered: it is the bridge gap.
* `narrow_iff`: no fifth is wider than pure exactly when the bridge lies between the
  schismatic third `5 o - 8 P` and the Pythagorean third `4 P - 2 o`.
* `mirror`, `rotate_six`, `rotate_six_third`: rotating the circle by six fifths (a tritone) is
  the same as replacing the bridge `X` by its mirror `3 o - 4 P - X`. So every bridge above
  the midpoint `(3 o - 4 P) / 2` is a bridge below it, a tritone away.
* `far_key`: so the tonic at position 9 is a second home key, with the major third
  `mirror o X` and its own ii on the other gap.
* `served_keys`: positions 3 and 9 are the only tonics whose I, IV, V chords all have pure
  fifths and thirds narrower than Pythagorean. The two keys a hybrid circle serves are always
  a tritone apart.
* `near_sub_far`, `near_closer_iff`: the near key's thirds are closer to pure than the far
  key's exactly when the bridge is below the midpoint, which is the even split of
  `HybridMean.even_split`.
* `bridge_order`: the schismatic, pure, midpoint, mean and Pythagorean bridges are in that
  order. So Stretched Helmholtz and Baroque Clavitone favour the near key, and Romantic
  Meantone favours the far key, by a schisma.
-/

open Real Finset

namespace TuningLean

namespace HybridMean

/-- **The home key.** With the tonic at position 3: the fifths of IV, I, V, vi, iii (roots
2, 3, 4, 6, 7) are pure; the major thirds of IV, I, V (positions 2, 3, 4), which are also
the major thirds inside ii, vi, iii, all equal the bridge `X`; and the fifth of ii (root 5)
is the bridge gap, narrow by the Pythagorean third's excess over the bridge. -/
theorem home_key (o X : ℝ) :
    (∀ r, (r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 7) → fifth o X r = P) ∧
    (∀ i, (i = 2 ∨ i = 3 ∨ i = 4) → third (fifth o X) o i = X) ∧
    fifth o X 5 = P - (4 * P - 2 * o - X) := by
  refine ⟨fun r hr => ?_, fun i hi => ?_, ?_⟩
  · exact fifth_pure o X (by omega) (by omega) (by omega)
  · exact third_bridge o X (by omega)
  · rw [fifth_gap1]; ring

/-- **The valid bridges.** No fifth of the circle is wider than pure exactly when the bridge
lies between the schismatic third and the Pythagorean third. -/
theorem narrow_iff (o X : ℝ) :
    (∀ k < 12, fifth o X k ≤ P) ↔ 5 * o - 8 * P ≤ X ∧ X ≤ 4 * P - 2 * o := by
  constructor
  · intro h
    have h5 := h 5 (by norm_num)
    have h11 := h 11 (by norm_num)
    rw [fifth_gap1] at h5
    rw [fifth_gap2] at h11
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ k hk
    by_cases h5 : k = 5
    · subst h5; rw [fifth_gap1]; linarith
    by_cases h11 : k = 11
    · subst h11; rw [fifth_gap2]; linarith
    rw [fifth_pure o X hk h5 h11]

/-! ## The mirror: a tritone rotation -/

/-- The mirror of a bridge: the third that the far group of thirds takes. -/
noncomputable def mirror (o X : ℝ) : ℝ := 3 * o - 4 * P - X

/-- Mirroring twice gives the bridge back. -/
lemma mirror_mirror (o X : ℝ) : mirror o (mirror o X) = X := by unfold mirror; ring

/-- The mirror is its own bridge exactly at the midpoint. -/
lemma mirror_eq_self (o X : ℝ) : mirror o X = X ↔ X = (3 * o - 4 * P) / 2 := by
  unfold mirror; constructor <;> intro h <;> linarith

/-- The mirror swaps the two ends of the valid range, so it keeps a bridge valid. -/
theorem mirror_valid (o X : ℝ) :
    (5 * o - 8 * P ≤ mirror o X ∧ mirror o X ≤ 4 * P - 2 * o) ↔
      (5 * o - 8 * P ≤ X ∧ X ≤ 4 * P - 2 * o) := by
  unfold mirror; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

set_option linter.unusedTactic false in
/-- **Rotating by a tritone mirrors the bridge.** The fifth six positions on is the fifth of
the circle built on the mirror bridge. -/
theorem rotate_six (o X : ℝ) {k : ℕ} (hk : k < 12) :
    fifth o X ((k + 6) % 12) = fifth o (mirror o X) k := by
  interval_cases k <;> (norm_num [fifth, pos, mirror] <;> ring)

/-- The same for the thirds: the third six positions on is the mirror circle's third. -/
theorem rotate_six_third (o X : ℝ) (i : ℕ) :
    third (fifth o X) o (i + 6) = third (fifth o (mirror o X)) o i := by
  have h : ∀ j, fifth o X ((i + 6 + j) % 12) = fifth o (mirror o X) ((i + j) % 12) := by
    intro j
    rw [← rotate_six o X (Nat.mod_lt _ (by norm_num))]
    congr 1; omega
  have h0 := h 0
  simp only [add_zero] at h0
  unfold third
  rw [h0, h 1, h 2, h 3]

/-- **The far key.** The tonic at position 9 is a home key for the mirror bridge: the fifths
of IV, I, V, vi, iii (roots 8, 9, 10, 0, 1) are pure, the major thirds of all six chords
equal `mirror o X`, and the fifth of ii (root 11) is the other gap. -/
theorem far_key (o X : ℝ) :
    (∀ r, (r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 0 ∨ r = 1) → fifth o X r = P) ∧
    (∀ i, (i = 8 ∨ i = 9 ∨ i = 10) → third (fifth o X) o i = mirror o X) ∧
    fifth o X 11 = P - (4 * P - 2 * o - mirror o X) := by
  refine ⟨fun r hr => ?_, fun i hi => ?_, ?_⟩
  · exact fifth_pure o X (by omega) (by omega) (by omega)
  · rw [third_gap2 o X (by omega)]; rfl
  · rw [fifth_gap2]; unfold mirror; ring

/-! ## The two keys a circle serves -/

set_option linter.unusedTactic false in
/-- **The served keys are a tritone apart.** For a bridge strictly inside the valid range,
the tonics whose I, IV, V chords (roots `p`, `p + 11`, `p + 1` around the circle) all have
pure fifths and thirds narrower than Pythagorean are exactly positions 3 and 9. -/
theorem served_keys (o X : ℝ) (h1 : 5 * o - 8 * P < X) (h2 : X < 4 * P - 2 * o) {p : ℕ}
    (hp : p < 12) :
    (∀ d, (d = 11 ∨ d = 0 ∨ d = 1) →
      fifth o X ((p + d) % 12) = P ∧ third (fifth o X) o (p + d) < 4 * P - 2 * o) ↔
      (p = 3 ∨ p = 9) := by
  constructor
  · intro h
    have a := h 11 (Or.inl rfl)
    have b := h 0 (Or.inr (Or.inl rfl))
    have c := h 1 (Or.inr (Or.inr rfl))
    interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (exfalso
         try norm_num [third, fifth, pos] at a
         try norm_num [third, fifth, pos] at b
         try norm_num [third, fifth, pos] at c
         try linarith)
  · rintro (rfl | rfl) d (rfl | rfl | rfl) <;>
      (norm_num [third, fifth, pos]; constructor <;> linarith)

/-- The near thirds exceed the far thirds by twice the bridge's distance above the
midpoint. -/
theorem near_sub_far (o X : ℝ) {i j : ℕ} (hi : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5)
    (hj : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) :
    third (fifth o X) o i - third (fifth o X) o j = 2 * X - (3 * o - 4 * P) := by
  rw [third_bridge o X hi, third_gap2 o X hj]; ring

/-- Two pure thirds fall short of the far end: `2 L < 3 - 4 P`, by `2 synt - pyth`. -/
lemma two_L_lt : 2 * L < 3 - 4 * P := by
  have h := eight_pyth_lt
  have hs := synt_pos
  unfold synt pyth at *
  linarith

/-- **Which key is better.** With pure octaves, the near key's thirds are closer to pure than
the far key's exactly when the bridge is below the midpoint. -/
theorem near_closer_iff (X : ℝ) {i j : ℕ} (hi : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5)
    (hj : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) :
    |third (fifth 1 X) 1 i - L| < |third (fifth 1 X) 1 j - L| ↔ X < (3 - 4 * P) / 2 := by
  rw [third_bridge 1 X hi, third_gap2 1 X hj, ← sq_lt_sq]
  have hpos := two_L_lt
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 4 * P - 2 * L)
      (by linarith : (0 : ℝ) ≤ 2 * X - (3 - 4 * P))]
  · intro h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 3 - 4 * P - 2 * L)
      (by linarith : (0 : ℝ) < 3 - 4 * P - 2 * X)]

/-- The midpoint is the even split of `even_split`: half a schisma below the mean third. -/
lemma midpoint_eq : (3 - 4 * P) / 2 = mean3 - schisma / 2 := by
  rw [mean3_eq]; unfold schisma pyth synt; ring

/-- **The named bridges in order**, with pure octaves: schismatic (Stretched Helmholtz),
pure (Baroque Clavitone), the midpoint, mean (Romantic Meantone), Pythagorean. The first two
favour the near key and the mean favours the far key. -/
theorem bridge_order :
    helmX 1 < L ∧ L < (3 - 4 * P) / 2 ∧ (3 - 4 * P) / 2 < mean3 ∧ mean3 < 4 * P - 2 := by
  have hs := synt_pos
  have hc := schisma_pos
  have h2 := two_L_lt
  refine ⟨?_, by linarith, ?_, ?_⟩
  · unfold helmX schisma pyth synt at *; linarith
  · rw [midpoint_eq]; linarith
  · rw [mean3_eq]; unfold synt at hs; linarith

end HybridMean

end TuningLean
