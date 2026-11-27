import Mathlib
import TuningLean.TwoStep

/-!
# Kersting's Theorem 2, as a corollary of the two-step structure

Götz Kersting, "The Mathematical Structure of Pythagorean-like Tuning Systems", *The
Mathematical Intelligencer* (2025), generates a 12 note scale from a fifth `φ` and an octave
`o` (which may be stretched): note `k` is `φ^k` brought down `⌊7k/12⌋` octaves. His
Theorem 2 says that, under his condition (S1) that the apotome `A = φ⁷/o⁴` and the limma
`λ = o³/φ⁵` both exceed 1, note `k` sits at chromatic position `7k mod 12`, and every step of
the chromatic scale is an apotome or a limma.

This is the `N = 12` case of `TwoStep`: the apotome is the above-1 record (7 fifths over 4
octaves), the limma the reciprocal below-1 record (5 fifths over 3 octaves), and (S1) is
exactly the pair of sign conditions `4 < 7 α` and `5 α < 3`, with `α = log_o φ`.

* `kersting_twoStep`: (S1) gives `TwoStep (log_o φ) 12 7 7 4 5 3`.
* `kersting_two`: Kersting's Theorem 2, in his multiplicative form.
* `kersting_pythagorean`, `kersting_equalPythagorean`: Pythagorean tuning and Equal
  Pythagorean (Cordier's temperament) satisfy (S1).
-/

open Real

namespace TuningLean

namespace Kersting

/-- Kersting's note `k`: the `k`th fifth `φ^k`, brought down `⌊7k/12⌋` octaves `o`. -/
noncomputable def note (φ o : ℝ) (k : ℕ) : ℝ := φ ^ k / o ^ (k * 7 / 12)

variable {φ o : ℝ}

lemma logb_apotome (hφ : 0 < φ) (ho : 1 < o) :
    logb o (φ ^ 7 / o ^ 4) = 7 * logb o φ - 4 := by
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one ho]
  push_cast; ring

lemma logb_limma (hφ : 0 < φ) (ho : 1 < o) :
    logb o (o ^ 3 / φ ^ 5) = 3 - 5 * logb o φ := by
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one ho]
  push_cast; ring

/-- **Condition (S1) is the two-step condition.** If the apotome and the limma both exceed
1, the 12 note circle of `α = log_o φ` is a two-step circle, with records 7 fifths over 4
octaves and 5 fifths over 3 octaves. -/
theorem kersting_twoStep (hφ : 0 < φ) (ho : 1 < o)
    (hA : 1 < φ ^ 7 / o ^ 4) (hL : 1 < o ^ 3 / φ ^ 5) :
    TwoStep (logb o φ) 12 7 7 4 5 3 := by
  have a := Real.logb_pos ho hA
  have l := Real.logb_pos ho hL
  rw [logb_apotome hφ ho] at a
  rw [logb_limma hφ ho] at l
  exact ⟨rfl, rfl, by norm_num, by norm_num, by norm_num,
    by push_cast; linarith, by push_cast; linarith⟩

/-- Kersting's note is the octave `o` raised to the fractional part of `k log_o φ`. -/
lemma note_eq (hφ : 0 < φ) (ho : 1 < o) (h : TwoStep (logb o φ) 12 7 7 4 5 3) {k : ℕ}
    (hk : k < 12) : note φ o k = o ^ Int.fract ((k : ℝ) * logb o φ) := by
  have hfl := h.floor_eq hk
  have ho0 : 0 < o := by linarith
  rw [← Int.self_sub_floor, hfl, Int.cast_natCast,
    Real.rpow_sub ho0, Real.rpow_natCast, mul_comm, Real.rpow_mul ho0.le,
    Real.rpow_logb ho0 ho.ne' hφ, Real.rpow_natCast]
  rfl

/-- **Kersting's Theorem 2.** For a fifth `φ` and an octave `o > 1` whose apotome
`A = φ⁷/o⁴` and limma `λ = o³/φ⁵` both exceed 1:

1. every note `φ^k / o^⌊7k/12⌋` lies in the octave `[1, o)`;
2. the notes are ordered by chromatic position `7k mod 12`;
3. from every note but the highest, the next note up is note `k + 7 (mod 12)`, with no
   note between them, and the step is the apotome `A` if `k + 7 < 12` and the limma `λ`
   otherwise;
4. the step from the highest note (note 5) up to the octave is the limma `λ`. -/
theorem kersting_two (hφ : 0 < φ) (ho : 1 < o)
    (hA : 1 < φ ^ 7 / o ^ 4) (hL : 1 < o ^ 3 / φ ^ 5) :
    (∀ k < 12, 1 ≤ note φ o k ∧ note φ o k < o) ∧
    (∀ j < 12, ∀ k < 12, note φ o j < note φ o k ↔ j * 7 % 12 < k * 7 % 12) ∧
    (∀ k < 12, k * 7 % 12 + 1 < 12 →
      (∀ j < 12, ¬ (note φ o k < note φ o j ∧ note φ o j < note φ o ((k + 7) % 12))) ∧
      ((k + 7 < 12 ∧ note φ o ((k + 7) % 12) / note φ o k = φ ^ 7 / o ^ 4) ∨
        (12 ≤ k + 7 ∧ note φ o ((k + 7) % 12) / note φ o k = o ^ 3 / φ ^ 5))) ∧
    o / note φ o 5 = o ^ 3 / φ ^ 5 := by
  have h := kersting_twoStep hφ ho hA hL
  have ho0 : 0 < o := by linarith
  set α := logb o φ with hα
  have hn : ∀ k < 12, note φ o k = o ^ Int.fract ((k : ℝ) * α) := fun k hk =>
    note_eq hφ ho h hk
  have hlt : ∀ x y : ℝ, o ^ x < o ^ y ↔ x < y := fun x y => Real.rpow_lt_rpow_left_iff ho
  have hdiv : ∀ x y : ℝ, o ^ y / o ^ x = o ^ (y - x) := fun x y =>
    (Real.rpow_sub ho0 y x).symm
  have hA' : o ^ (7 * α - 4) = φ ^ 7 / o ^ 4 := by
    rw [hα, ← logb_apotome hφ ho, Real.rpow_logb ho0 ho.ne' (by positivity)]
  have hL' : o ^ (3 - 5 * α) = o ^ 3 / φ ^ 5 := by
    rw [hα, ← logb_limma hφ ho, Real.rpow_logb ho0 ho.ne' (by positivity)]
  refine ⟨fun k hk => ?_, fun j hj k hk => ?_, fun k hk htop => ?_, ?_⟩
  · rw [hn k hk]
    refine ⟨?_, ?_⟩
    · simpa using Real.rpow_le_rpow_of_exponent_le ho.le (Int.fract_nonneg ((k : ℝ) * α))
    · simpa using Real.rpow_lt_rpow_of_exponent_lt ho (Int.fract_lt_one ((k : ℝ) * α))
  · rw [hn j hj, hn k hk, hlt]
    exact h.pos_lt_iff hj hk
  · have hk' : (k + 7) % 12 < 12 := Nat.mod_lt _ (by norm_num)
    obtain ⟨hbetween, hsteps⟩ := h.step hk htop
    refine ⟨fun j hj ⟨h1, h2⟩ => hbetween j hj ⟨?_, ?_⟩, ?_⟩
    · rwa [hn k hk, hn j hj, hlt] at h1
    · rwa [hn j hj, hn _ hk', hlt] at h2
    · rw [hn _ hk', hn k hk, hdiv]
      rcases hsteps with ⟨h7, e⟩ | ⟨h7, e⟩
      · left; refine ⟨h7, ?_⟩; rw [e, ← hA']; push_cast; ring_nf
      · right; refine ⟨h7, ?_⟩; rw [e, ← hL']; push_cast; ring_nf
  · obtain ⟨-, -, e⟩ := h.largest
    rw [hn 5 (by norm_num)]
    nth_rewrite 1 [← Real.rpow_one o]
    rw [hdiv, ← hL']
    push_cast at e ⊢
    rw [e]

/-- Pythagorean tuning (pure fifths and octaves) satisfies (S1): the apotome 2187/2048 and
the limma 256/243 both exceed 1. -/
theorem kersting_pythagorean :
    1 < (3 / 2 : ℝ) ^ 7 / 2 ^ 4 ∧ 1 < (2 : ℝ) ^ 3 / (3 / 2) ^ 5 := by
  constructor <;> norm_num

/-- Equal Pythagorean temperament (Cordier's), with pure fifths and the octave `2 s`,
satisfies (S1): both semitones are `(2 s)^(1/12) > 1`. -/
theorem kersting_equalPythagorean :
    1 < (3 / 2 : ℝ) ^ 7 / (2 * stretch) ^ 4 ∧ 1 < (2 * stretch) ^ 3 / (3 / 2) ^ 5 := by
  obtain ⟨lo, hi⟩ := stretch_bounds
  constructor
  · rw [one_lt_div (by positivity)]
    calc (2 * stretch) ^ 4 < (2 * 1.002) ^ 4 := by gcongr
      _ < (3 / 2 : ℝ) ^ 7 := by norm_num
  · rw [one_lt_div (by positivity)]
    calc (3 / 2 : ℝ) ^ 5 < (2 * 1.0019) ^ 3 := by norm_num
      _ < (2 * stretch) ^ 3 := by gcongr

end Kersting

end TuningLean
