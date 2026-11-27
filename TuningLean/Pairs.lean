import Mathlib
import TuningLean.Kersting

/-!
# Intervals in pairs

In a two-step circle (any circle of comma space), every interval of `j` steps takes only
two sizes, and they differ by exactly the circle's comma `ε = N α - D`. With `c = j m mod N`,
the larger size `(j + c ε) / N` is `c` intervals less `⌊c D / N⌋` octaves, and occurs from
`N - c` positions; the smaller size, a comma less, occurs from the other `c` positions.

For Kersting's 12 note scales (`N = 12`, `m = 7`), `c` is his `p(j) = 7 j mod 12`, giving
his counts `12 - p(j)` and `p(j)`. For major thirds (`j = 4`, `p(4) = 4`): 8 Pythagorean
ditones and 4 diminished 4ths.

Positions are sorted pitch positions, extended past the octave (`stepPitch_add_N`), so an
interval may wrap around the octave.

* `stepPitch_add_N`: one more octave of positions is one octave higher.
* `pairs`: the `j`-step interval from any position is one of the two sizes, according to
  whether the note at that position plus `c` stays below `N`.
* `pair_upper`: the larger size is `c` intervals less `⌊c D / N⌋` octaves.
* `pairs_count`: the smaller size occurs from exactly `c` of the `N` positions.
* `kersting_pairs`: Kersting's "intervals in pairs" for 12 note scales.
-/

open Real Finset

namespace TuningLean

namespace TwoStep

variable {α : ℝ} {N D m d m' d' : ℕ}

/-- Positions repeat every `N`, one octave higher. -/
lemma stepPitch_add_N (h : TwoStep α N D m d m' d') (p : ℕ) :
    stepPitch α N D m (p + N) = stepPitch α N D m p + 1 := by
  have hN0 : (N : ℝ) ≠ 0 := h.N_pos'.ne'
  have e : (p + N) * m % N = p * m % N := by
    rw [add_mul, Nat.add_mul_mod_self_left]
  unfold stepPitch
  rw [e]
  push_cast
  field_simp
  ring

/-- **Intervals in pairs.** The interval of `j` steps from sorted position `q` is
`(j + c ε) / N` if the note at `q` plus `c = j m mod N` stays below `N`, and a comma `ε`
less otherwise. -/
theorem pairs (h : TwoStep α N D m d m' d') (q j : ℕ) :
    (q * m % N + j * m % N < N ∧
      stepPitch α N D m (q + j) - stepPitch α N D m q =
        (j + (j * m % N : ℕ) * (N * α - D)) / N) ∨
    (N ≤ q * m % N + j * m % N ∧
      stepPitch α N D m (q + j) - stepPitch α N D m q =
        (j + (j * m % N : ℕ) * (N * α - D)) / N - (N * α - D)) := by
  have hN := h.N_pos
  have hN0 : (N : ℝ) ≠ 0 := h.N_pos'.ne'
  have e : (q + j) * m % N = (q * m % N + j * m % N) % N := by
    rw [add_mul, Nat.add_mod]
  have h1 := Nat.mod_lt (q * m) hN
  have h2 := Nat.mod_lt (j * m) hN
  unfold stepPitch
  rw [e]
  rcases lt_or_ge (q * m % N + j * m % N) N with hlt | hge
  · left
    refine ⟨hlt, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    push_cast
    field_simp
    ring
  · right
    refine ⟨hge, ?_⟩
    have hv : (q * m % N + j * m % N) % N = q * m % N + j * m % N - N := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hv, Nat.cast_sub hge]
    push_cast
    field_simp
    ring

/-- **The larger size is `c` intervals less `⌊c D / N⌋` octaves**, for `j < N`. -/
theorem pair_upper (h : TwoStep α N D m d m' d') {j : ℕ} (hj : j < N) :
    (j + (j * m % N : ℕ) * (N * α - D)) / N =
      (j * m % N : ℕ) * α - ((j * m % N * D / N : ℕ) : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := h.N_pos'.ne'
  have hc : j * m % N * D % N = j := h.pos_mul hj
  have hqr : ((j * m % N * D : ℕ) : ℝ) =
      N * ((j * m % N * D / N : ℕ) : ℝ) + ((j * m % N * D % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (j * m % N * D) N).symm
  rw [hc] at hqr
  push_cast at hqr
  field_simp
  linear_combination -hqr

/-- **The counts.** Of the `N` positions, exactly `c = j m mod N` begin the smaller size. -/
theorem pairs_count (h : TwoStep α N D m d m' d') (j : ℕ) :
    ((range N).filter fun q => N ≤ q * m % N + j * m % N).card = j * m % N := by
  have hN := h.N_pos
  have hc := Nat.mod_lt (j * m) hN
  have hbij : ((range N).filter fun q => N ≤ q * m % N + j * m % N).card =
      ((range N).filter fun n => N ≤ n + j * m % N).card := by
    apply Finset.card_nbij' (fun q => q * m % N) (fun n => n * D % N)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨Nat.mod_lt _ hN, hq.2⟩
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨Nat.mod_lt _ hN, ?_⟩
      rw [h.mul_pos_eq hn.1]; exact hn.2
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq
      exact h.pos_mul hq.1
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      exact h.mul_pos_eq hn.1
  rw [hbij, show ((range N).filter fun n => N ≤ n + j * m % N) = Finset.Ico (N - j * m % N) N by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Nat.card_Ico]
  omega

end TwoStep

namespace Kersting

/-- **Kersting's intervals in pairs.** For a fifth `φ` and an octave `o > 1` satisfying (S1),
with `α = log_o φ`: the interval of `j` semitones from any position of the 12 note scale is
either `(j + p(j) ε) / 12` or a comma `ε = 12 α - 7` less, where `p(j) = 7 j mod 12`, and the
smaller size occurs from exactly `p(j)` of the 12 positions. -/
theorem kersting_pairs {φ o : ℝ} (hφ : 0 < φ) (ho : 1 < o)
    (hA : 1 < φ ^ 7 / o ^ 4) (hL : 1 < o ^ 3 / φ ^ 5) (j : ℕ) :
    (∀ q, (stepPitch (logb o φ) 12 7 7 (q + j) - stepPitch (logb o φ) 12 7 7 q =
        (j + (j * 7 % 12 : ℕ) * (12 * logb o φ - 7)) / 12 ∨
      stepPitch (logb o φ) 12 7 7 (q + j) - stepPitch (logb o φ) 12 7 7 q =
        (j + (j * 7 % 12 : ℕ) * (12 * logb o φ - 7)) / 12 - (12 * logb o φ - 7))) ∧
    ((range 12).filter fun q => 12 ≤ q * 7 % 12 + j * 7 % 12).card = j * 7 % 12 := by
  have h := kersting_twoStep hφ ho hA hL
  refine ⟨fun q => ?_, h.pairs_count j⟩
  rcases h.pairs q j with ⟨-, e⟩ | ⟨-, e⟩
  · left; push_cast at e ⊢; exact e
  · right; push_cast at e ⊢; exact e

/-- For major thirds (`j = 4`), the smaller size occurs from 4 positions and the larger from
8: four diminished 4ths and eight Pythagorean ditones. -/
example : (4 * 7 % 12 : ℕ) = 4 := by norm_num

end Kersting

end TuningLean
