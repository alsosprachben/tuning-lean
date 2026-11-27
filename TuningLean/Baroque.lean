import Mathlib
import TuningLean.Semitones

/-!
# Baroque Clavitone: the hybrid circle with a pure third bridge

Baroque Clavitone Temperament is the hybrid circle of `HybridMean.lean` with the bridge set to
a pure 5/4 (C4–E4), and the circle starting two fifths lower: chain one B♭ F C G D A, chain
two E B F♯ C♯ G♯ D♯ (its rational 4th E3–B2 is a pure 5th E–B with pure octaves). Positions
along the circle are `0 = B♭, 1 = F, 2 = C, …, 6 = E, …, 11 = D♯`, and the bridge runs from
position 2 (C) to position 6 (E). With pure octaves:

* `bq_gaps`: the gap A–E is a syntonic comma narrow and the gap D♯–B♭ a schisma narrow.
* `bq_thirds`: the four 3rds on C, G, D, A are pure; the four on F♯, C♯, G♯, D♯ are a schisma
  short of Pythagorean; the four on B♭, F, E, B are Pythagorean.
* `bq_four`: so it reaches the limit of four pure 3rds.
* `bq_semitones`, `bq_kersting`: by Kersting's Theorem 3, its semitones are five just
  chromatic semitones 135/128 (on B♭, F, C, G, D), five just diatonic semitones 16/15 (on E,
  B, F♯, C♯, G♯), and two Pythagorean limmas 256/243 (on A and D♯).
-/

open Real Finset

namespace TuningLean

namespace HybridMean

open Kersting.Irregular

/-- **Baroque Clavitone's gaps**: with the pure third bridge and pure octaves, A–E is a
syntonic comma narrow and D♯–B♭ a schisma narrow. -/
theorem bq_gaps : P - fifth 1 L 5 = synt ∧ P - fifth 1 L 11 = schisma := by
  rw [fifth_gap1, fifth_gap2]; unfold schisma pyth synt; constructor <;> ring

/-- **Baroque Clavitone's thirds**: four pure (on C, G, D, A), four a schisma short of
Pythagorean (on F♯, C♯, G♯, D♯), and four Pythagorean (on B♭, F, E, B). -/
theorem bq_thirds :
    (∀ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) → third (fifth 1 L) 1 i = L) ∧
    (∀ i, (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) →
      third (fifth 1 L) 1 i = (4 * P - 2) - schisma) ∧
    (∀ i, (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) → third (fifth 1 L) 1 i = 4 * P - 2) := by
  refine ⟨fun i hi => third_bridge 1 L hi, fun i hi => ?_, fun i hi => ?_⟩
  · rw [third_gap2 1 L hi]; unfold schisma pyth synt; ring
  · rw [third_pyth 1 L hi]; ring

/-- **Baroque Clavitone reaches the limit of four pure thirds** (with pure octaves). -/
theorem bq_four : ((range 12).filter fun i => third (fifth 1 L) 1 i ≤ L).card = 4 := by
  classical
  obtain ⟨h1, h2⟩ := bq_gaps
  have hnarrow : ∀ i < 12, fifth 1 L i ≤ P := by
    intro i hi
    by_cases hi5 : i = 5
    · subst hi5; linarith [synt_pos]
    by_cases hi11 : i = 11
    · subst hi11; linarith [schisma_pos]
    rw [fifth_pure 1 _ hi hi5 hi11]
  apply le_antisymm (at_most_four _ (by rw [fifth_sum]; ring) hnarrow)
  obtain ⟨hb, -, -⟩ := bq_thirds
  have hsub : ({2, 3, 4, 5} : Finset ℕ) ⊆
      (range 12).filter fun i => third (fifth 1 L) 1 i ≤ L := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (hb i hi).le⟩
  exact le_trans (by decide) (Finset.card_le_card hsub)

/-- Baroque Clavitone's eleven fifths from B♭, in Kersting's indexing `f 1, …, f 11`. -/
noncomputable def bqFifths (k : ℕ) : ℝ := fifth 1 L (k - 1)

lemma S_bq : ∀ k, S bqFifths k = pos 1 L k := by
  intro k
  induction k with
  | zero => simp [S, pos]
  | succ k ih => simp only [S, ih, bqFifths, Nat.add_sub_cancel, fifth]; ring

/-- The just chromatic semitone 135/128 is three fifths and a pure third less two octaves. -/
lemma logb_135_128 : logb 2 (135 / 128) = 3 * P + L - 2 := by
  rw [show (135 / 128 : ℝ) = (3 / 2) ^ 3 * (5 / 4) / 2 ^ 2 by norm_num,
    Real.logb_div (x := (3 / 2) ^ 3 * (5 / 4)) (y := 2 ^ 2) (by norm_num) (by norm_num),
    Real.logb_mul (x := (3 / 2) ^ 3) (y := 5 / 4) (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold P L; push_cast; ring

/-- The just diatonic semitone 16/15 is an octave less a fifth and a pure third. -/
lemma logb_16_15 : logb 2 (16 / 15) = 1 - P - L := by
  rw [show (16 / 15 : ℝ) = 2 / ((3 / 2) * (5 / 4)) by norm_num,
    Real.logb_div (x := 2) (y := (3 / 2) * (5 / 4)) (by norm_num) (by norm_num),
    Real.logb_mul (x := 3 / 2) (y := 5 / 4) (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)]
  unfold P L; ring

/-- The Pythagorean limma 256/243 is three octaves less five fifths. -/
lemma logb_256_243 : logb 2 (256 / 243) = 3 - 5 * P := by
  rw [show (256 / 243 : ℝ) = 2 ^ 3 / (3 / 2) ^ 5 by norm_num,
    Real.logb_div (x := 2 ^ 3) (y := (3 / 2) ^ 5) (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold P; push_cast; ring

/-- **Baroque Clavitone's semitones**, with pure octaves: five just chromatic semitones
135/128 (on B♭, F, C, G, D), five just diatonic semitones 16/15 (on E, B, F♯, C♯, G♯), and
two Pythagorean limmas 256/243 (on A and D♯). -/
theorem bq_semitones :
    (∀ k ≤ 4, ρ bqFifths 1 k = logb 2 (135 / 128)) ∧
    ρ bqFifths 1 5 = logb 2 (256 / 243) ∧
    (∀ k, 6 ≤ k → k ≤ 10 → ρ bqFifths 1 k = logb 2 (16 / 15)) ∧
    ρ bqFifths 1 11 = logb 2 (256 / 243) := by
  rw [logb_135_128, logb_16_15, logb_256_243]
  refine ⟨fun k hk => ?_, ?_, fun k hk6 hk => ?_, ?_⟩
  · interval_cases k <;> (norm_num [ρ, S_bq, pos]; ring)
  · norm_num [ρ, S_bq, pos]
  · interval_cases k <;> (norm_num [ρ, S_bq, pos]; ring)
  · norm_num [ρ, S_bq, pos]

/-- All twelve semitones of Baroque Clavitone are positive (Kersting's (S2)), so by his
Theorem 3 its notes fall in chromatic order with the semitones of `bq_semitones`. -/
theorem bq_kersting :
    (∀ k ≤ 11, 0 < ρ bqFifths 1 k) ∧
    (∀ j ≤ 11, ∀ k ≤ 11, s bqFifths 1 j < s bqFifths 1 k ↔ p j < p k) ∧
    (∀ i ≤ 11, s bqFifths 1 (p (i + 1)) - s bqFifths 1 (p i) = ρ bqFifths 1 (p i)) := by
  obtain ⟨ha, h5, hl, h11⟩ := bq_semitones
  have h1 : 0 < logb 2 (135 / 128) := Real.logb_pos (by norm_num) (by norm_num)
  have h2 : 0 < logb 2 (16 / 15) := Real.logb_pos (by norm_num) (by norm_num)
  have h3 : 0 < logb 2 (256 / 243) := Real.logb_pos (by norm_num) (by norm_num)
  have hS2 : ∀ k ≤ 11, 0 < ρ bqFifths 1 k := by
    intro k hk
    rcases (show k ≤ 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 10) ∨ k = 11 by omega) with h | rfl | h | rfl
    · rw [ha k h]; exact h1
    · rw [h5]; exact h3
    · rw [hl k h.1 h.2]; exact h2
    · rw [h11]; exact h3
  obtain ⟨-, h2', h3', -⟩ := kersting_three bqFifths 1 hS2
  exact ⟨hS2, h2', h3'⟩

end HybridMean

end TuningLean
