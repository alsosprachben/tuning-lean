import Mathlib
import TuningLean.HybridMean
import TuningLean.Kersting

/-!
# The semitones of Romantic Meantone, by Kersting's Theorem 3

Romantic Meantone (the hybrid mean of `HybridMean.lean`) is a chain of eleven fifths from C,
C G D A E B F♯ C♯ G♯ D♯ A♯ F, all pure except B–F♯. By Kersting's Theorem 3
(`Kersting.Irregular.kersting_three`), its notes fall in chromatic order and its semitones
are his apotomes and limmas, which here are, with pure octaves:

* the five apotomes on C, G, D, A, E (C–C♯, G–G♯, D–D♯, A–A♯, E–F): each the Pythagorean
  apotome less half a syntonic comma;
* the five limmas on F♯, C♯, G♯, D♯, A♯ (F♯–G, C♯–D, G♯–A, D♯–E, A♯–B): each the
  Pythagorean limma plus half a syntonic comma;
* the two limmas on B and F (B–C, F–F♯): Pythagorean limmas.

So the chromatic scale has three semitone sizes, not the two of a regular system.
-/

open Real

namespace TuningLean

namespace HybridMean

open Kersting.Irregular

/-- Romantic Meantone's eleven fifths, in Kersting's indexing `f 1, …, f 11`. -/
noncomputable def rmFifths (k : ℕ) : ℝ := fifth 1 mean3 (k - 1)

lemma S_rm : ∀ k, S rmFifths k = pos 1 mean3 k := by
  intro k
  induction k with
  | zero => simp [S, pos]
  | succ k ih => simp only [S, ih, rmFifths, Nat.add_sub_cancel, fifth]; ring

lemma three_tenths_lt_L : (3 / 10 : ℝ) < L := by
  have h : 10 * L = logb 2 ((5 / 4) ^ 10) := by unfold L; rw [Real.logb_pow]; push_cast; ring
  have h8 : logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have : logb 2 8 < logb 2 ((5 / 4) ^ 10) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Romantic Meantone's semitones**, with pure octaves: five apotomes half a syntonic
comma narrower than Pythagorean, five limmas half a syntonic comma wider, and two
Pythagorean limmas (on B and F). -/
theorem rm_semitones :
    (∀ k ≤ 4, ρ rmFifths 1 k = (7 * P - 4) - synt / 2) ∧
    ρ rmFifths 1 5 = 3 - 5 * P ∧
    (∀ k, 6 ≤ k → k ≤ 10 → ρ rmFifths 1 k = (3 - 5 * P) + synt / 2) ∧
    ρ rmFifths 1 11 = 3 - 5 * P := by
  refine ⟨fun k hk => ?_, ?_, fun k hk6 hk => ?_, ?_⟩
  · interval_cases k <;> (norm_num [ρ, S_rm, pos, mean3_eq]; unfold synt; ring)
  · norm_num [ρ, S_rm, pos]
  · interval_cases k <;> (norm_num [ρ, S_rm, pos, mean3_eq]; unfold synt; ring)
  · norm_num [ρ, S_rm, pos]

/-- All twelve semitones of Romantic Meantone are positive: Kersting's condition (S2). -/
theorem rm_S2 : ∀ k ≤ 11, 0 < ρ rmFifths 1 k := by
  obtain ⟨ha, h5, hl, h11⟩ := rm_semitones
  have hP := log2_fifth_bounds
  have hL := three_tenths_lt_L
  have hs := synt_pos
  have hlim : 0 < 3 - 5 * P := by unfold P; linarith [hP.2]
  have hapo : 0 < (7 * P - 4) - synt / 2 := by unfold synt P at *; linarith [hP.1]
  intro k hk
  rcases (show k ≤ 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 10) ∨ k = 11 by omega) with h | rfl | h | rfl
  · rw [ha k h]; exact hapo
  · rw [h5]; exact hlim
  · rw [hl k h.1 h.2]; linarith
  · rw [h11]; exact hlim

/-- **Romantic Meantone is in chromatic order by Kersting's Theorem 3**: note `k` of its
chain of fifths is chromatic note `7k mod 12`, and the step from chromatic note `i` is the
semitone `ρ_{p(i)}` of `rm_semitones`. -/
theorem rm_kersting :
    (∀ j ≤ 11, ∀ k ≤ 11, s rmFifths 1 j < s rmFifths 1 k ↔ p j < p k) ∧
    (∀ i ≤ 11, s rmFifths 1 (p (i + 1)) - s rmFifths 1 (p i) = ρ rmFifths 1 (p i)) := by
  obtain ⟨-, h2, h3, -⟩ := kersting_three rmFifths 1 rm_S2
  exact ⟨h2, h3⟩

end HybridMean

end TuningLean
