import Mathlib
import TuningLean.Chains

/-!
# The harmonic series as a distribution over the keyboard

To weigh a tuning by how music uses it, this file takes the harmonic series itself as the
measure. Every key of the keyboard is a root, and on it stands
the stack of its first six harmonics: the root, and the keys 12, 19, 24, 28 and 31 above it
(C2, C3, G3, C4, E4, G4). The harmonics are not weighted. All those stacks together say how
often each interval is sounded at each height of the keyboard.

This file proves what the distribution says by itself. The scores of particular tuning
schemes against it are computed by `scripts/harmonic_stack.py`, and are not proved.

* `stackKey`, `stackKey_nearest`: on a keyboard of 12 notes to the octave, each of the
  first six harmonics falls nearest the key given, less than half a key away.
* `stack_steps`: so the steps of a stack are an 8th, a 5th, a 4th, a major 3rd and a minor
  3rd, of 12, 7, 5, 4 and 3 keys.
* `roots_88`: 57 stacks fit on a keyboard of 88 keys.
* `low_end_88`: **the low end is played in 8ths by count alone.** Counting keys from the
  bottom in twelves, the lowest twelve hold the lower note of twelve 8ths and of no other
  step. The next twelve add twelve 5ths and five 4ths, and no 3rd. The 3rds begin in the
  third twelve. The harmonic series doubles its notes with each octave up
  (`Receptor.harmonics_in_octave`), so its wide steps lie low.
* `fifth_needs_none`, `fourth_needs_one`, `major_third_needs_two`,
  `minor_third_needs_two`: in chains of 5ths joined by octaves, the steps of a stack above
  the 8th can be reached through no octave, one, two and two, and through no fewer. Any two
  keys at all are within three (`Chains.within_three_octaves`).

The script also weights the roots by key, taking only the stacks on the I, IV and V of a
major key. That is needed to see a temperament's choice of keys: with every root equally
likely, the major 3rds of any closed tuning of twelve notes average the same (`HybridMean`:
the twelve 3rds add up to four octaves). And with one stiffness for all the strings, a
reference octave in equal steps on matched octaves and chains of pure 5ths are the same
tuning exactly at the Equal Pythagorean coefficient (`Inharmonicity.closes_iff`), so their
scores cross there.

The script also scores skew: every tuned link is given an independent error, and the
variances add along the tuning sequence between two notes of a stack. In chains of pure
5ths the octaves cannot all be matched, since the seven kinds of octave share the comma
(`Routes.stretch_sum_fifths`, `Routes.wolf_octave`).

The trade between the two scores is the comma itself. In any tuning the twelve 5ths on twelve
neighbouring keys and the seven octaves on the lowest seven of them share it
(`Routes.comma_shared`), and tunings with the same octaves differ only in which 5ths the
stretch comes off (`Routes.fifths_of_octaves`). The clavitone procedures are stretch versions
of their circles, which put the stretch on their gap 5ths (`Routes.fourth_route`,
`HybridMean.stretch_gaps`, `Routes.Chained.gap`), where a tuning set inside one octave
scatters it over seven 5ths (`Routes.in_octave_chain`). The script scores them beside
historical colored tunings set that way: quarter-comma meantone and Pythagorean tuning with
their wolves, Kirnberger I and III, Werckmeister III and Vallotti.
-/

open Real

namespace TuningLean

namespace HarmonicStack

/-! ## The stack -/

/-- The key, counted from the root, nearest harmonic `n` of the root, on a keyboard of 12
notes to the octave, for the first six harmonics. -/
def stackKey : ℕ → ℕ
  | 1 => 0
  | 2 => 12
  | 3 => 19
  | 4 => 24
  | 5 => 28
  | 6 => 31
  | _ => 0

private theorem nearest_of_pow {n o : ℕ} (hn : 0 < n) (ho : 0 < o)
    (h1 : 2 ^ (2 * o - 1) < n ^ 24) (h2 : n ^ 24 < 2 ^ (2 * o + 1)) :
    |12 * logb 2 (n : ℝ) - o| < 1 / 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have e : logb 2 ((n : ℝ) ^ 24) = 24 * logb 2 (n : ℝ) := by
    rw [logb_pow]
    norm_num
  have l1 : ((2 * o - 1 : ℕ) : ℝ) < 24 * logb 2 (n : ℝ) := by
    rw [← e]
    have h3 : logb 2 ((2 : ℝ) ^ (2 * o - 1)) < logb 2 ((n : ℝ) ^ 24) :=
      logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast h1)
    rwa [logb_pow 2 2 (2 * o - 1), logb_self_eq_one (by norm_num), mul_one] at h3
  have l2 : 24 * logb 2 (n : ℝ) < ((2 * o + 1 : ℕ) : ℝ) := by
    rw [← e]
    have h3 : logb 2 ((n : ℝ) ^ 24) < logb 2 ((2 : ℝ) ^ (2 * o + 1)) :=
      logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast h2)
    rwa [logb_pow 2 2 (2 * o + 1), logb_self_eq_one (by norm_num), mul_one] at h3
  have c1 : ((2 * o - 1 : ℕ) : ℝ) = 2 * (o : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [c1] at l1
  push_cast at l2
  rw [abs_lt]
  constructor <;> linarith

/-- **Each of the first six harmonics falls nearest its key**, less than half a key away:
harmonic `n` lies `12 log₂ n` keys above the root. -/
theorem stackKey_nearest {n : ℕ} (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    |12 * logb 2 (n : ℝ) - stackKey n| < 1 / 2 := by
  interval_cases n
  · simp [stackKey]
  · simp [stackKey]
  · simpa [stackKey] using
      nearest_of_pow (n := 3) (o := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [stackKey] using
      nearest_of_pow (n := 4) (o := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [stackKey] using
      nearest_of_pow (n := 5) (o := 28) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa [stackKey] using
      nearest_of_pow (n := 6) (o := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The steps of a stack**: an 8th, a 5th, a 4th, a major 3rd and a minor 3rd, of 12, 7,
5, 4 and 3 keys. -/
theorem stack_steps :
    stackKey 2 - stackKey 1 = 12 ∧ stackKey 3 - stackKey 2 = 7 ∧ stackKey 4 - stackKey 3 = 5 ∧
      stackKey 5 - stackKey 4 = 4 ∧ stackKey 6 - stackKey 5 = 3 := by
  decide

/-! ## The distribution on 88 keys -/

/-- The roots whose stacks fit on a keyboard of `K` keys, numbered from the bottom. -/
def roots (K : ℕ) : Finset ℕ := (Finset.range K).filter fun r => r + stackKey 6 < K

/-- How many stacks on `K` keys have the lower note of the step above harmonic `n` among
the keys from `lo` up to, but not including, `hi`. -/
def stepCount (K n lo hi : ℕ) : ℕ :=
  ((roots K).filter fun r => lo ≤ r + stackKey n ∧ r + stackKey n < hi).card

/-- 57 stacks fit on a keyboard of 88 keys. -/
theorem roots_88 : (roots 88).card = 57 := by decide

/-- **The low end is played in 8ths by count alone.** On 88 keys, counted from the bottom in
twelves: the lowest twelve keys hold the lower note of twelve 8ths and of no other step of
any stack; the next twelve add twelve 5ths and five 4ths, and no 3rd; the third twelve hold
twelve of each wider step and eight minor 3rds. -/
theorem low_end_88 :
    (stepCount 88 1 0 12 = 12 ∧ stepCount 88 2 0 12 = 0 ∧ stepCount 88 3 0 12 = 0 ∧
        stepCount 88 4 0 12 = 0 ∧ stepCount 88 5 0 12 = 0) ∧
      (stepCount 88 1 12 24 = 12 ∧ stepCount 88 2 12 24 = 12 ∧ stepCount 88 3 12 24 = 5 ∧
        stepCount 88 4 12 24 = 0 ∧ stepCount 88 5 12 24 = 0) ∧
      (stepCount 88 1 24 36 = 12 ∧ stepCount 88 2 24 36 = 12 ∧ stepCount 88 3 24 36 = 12 ∧
        stepCount 88 4 24 36 = 12 ∧ stepCount 88 5 24 36 = 8) := by
  decide

/-! ## The steps of a stack in chains of 5ths -/

/-- A 5th needs no octave: it is a link of its chain. -/
theorem fifth_needs_none : ∃ k : ℤ, (7 : ℤ) = 12 * 0 + 7 * k := ⟨1, by norm_num⟩

/-- A 4th is an octave less a 5th, and cannot be reached through 5ths alone. -/
theorem fourth_needs_one :
    (∃ k : ℤ, (5 : ℤ) = 12 * 1 + 7 * k) ∧ ¬ ∃ k : ℤ, (5 : ℤ) = 12 * 0 + 7 * k := by
  refine ⟨⟨-1, by norm_num⟩, ?_⟩
  rintro ⟨k, hk⟩
  omega

/-- A major 3rd is four 5ths less two octaves, and cannot be reached through fewer. -/
theorem major_third_needs_two :
    (∃ k : ℤ, (4 : ℤ) = 12 * (-2) + 7 * k) ∧
      ¬ ∃ t k : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ (4 : ℤ) = 12 * t + 7 * k := by
  refine ⟨⟨4, by norm_num⟩, ?_⟩
  rintro ⟨t, k, h1, h2, h3⟩
  omega

/-- A minor 3rd is two octaves less three 5ths, and cannot be reached through fewer. -/
theorem minor_third_needs_two :
    (∃ k : ℤ, (3 : ℤ) = 12 * 2 + 7 * k) ∧
      ¬ ∃ t k : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ (3 : ℤ) = 12 * t + 7 * k := by
  refine ⟨⟨-3, by norm_num⟩, ?_⟩
  rintro ⟨t, k, h1, h2, h3⟩
  omega

end HarmonicStack

end TuningLean
