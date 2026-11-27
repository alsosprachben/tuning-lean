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
* `Irregular.kersting_three`: Kersting's Theorem 3, for eleven fifths that may all differ
  (Werckmeister, Kirnberger), in logarithmic sizes: under (S2), that all twelve semitones
  are positive, each stacked fifth comes down `⌊7k/12⌋` octaves, the notes are ordered by
  `7k mod 12`, the step from scale note `i` is the semitone `ρ_{p(i)}`, and the semitones
  add up to the octave.
* `Irregular.kersting_three_converse`, `Irregular.kersting_three_unique`: every chromatic
  scale arises this way, from unique positive fifths.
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


/-! ## Theorem 3: irregular temperaments

Kersting's Theorem 3 lets the eleven fifths `φ₁, …, φ₁₁` differ. We state it with
logarithmic sizes (for example in octaves or cents), so that products of ratios become
sums: `f k = log φₖ` and `O = log o`. Since the logarithm preserves order, this is
equivalent to his multiplicative statement. -/

namespace Irregular

/-- The first `k` fifths stacked: `f 1 + ⋯ + f k`. -/
noncomputable def S (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => S f k + f (k + 1)

/-- Kersting's `d(k) = ⌊7k/12⌋`: the octaves taken off the `k`th fifth in the regular case. -/
def d (k : ℕ) : ℕ := k * 7 / 12

/-- Kersting's chromatic position `p(k) = 7k mod 12`, with `p(12) = 12`. -/
def p (k : ℕ) : ℕ := if k = 12 then 12 else k * 7 % 12

/-- Kersting's `s_k`: the `k`th stacked fifth less `d(k)` octaves, with `s_12 = O`. -/
noncomputable def s (f : ℕ → ℝ) (O : ℝ) (k : ℕ) : ℝ :=
  if k = 12 then O else S f k - d k * O

/-- Kersting's semitones `ρ_k`: the apotomes `α_k = f_{k+1} + ⋯ + f_{k+7} - 4 O` for
`k ≤ 4`, and the limmas `λ_{k-5} = 3 O - (f_{k-4} + ⋯ + f_k)` for `5 ≤ k ≤ 11`. -/
noncomputable def ρ (f : ℕ → ℝ) (O : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 4 then S f (k + 7) - S f k - 4 * O else 3 * O - (S f k - S f (k - 5))

lemma p_p {k : ℕ} (hk : k ≤ 12) : p (p k) = k := by
  interval_cases k <;> decide

lemma p_le {k : ℕ} (hk : k ≤ 11) : p k ≤ 11 := by
  interval_cases k <;> decide

set_option linter.unusedTactic false in
/-- **Kersting's equation (18)**: the step from scale note `i` to `i + 1` is `ρ_{p(i)}`.
This holds for any fifths and octave, without (S2). -/
theorem step_eq (f : ℕ → ℝ) (O : ℝ) {i : ℕ} (hi : i ≤ 11) :
    s f O (p (i + 1)) - s f O (p i) = ρ f O (p i) := by
  interval_cases i <;> (norm_num [s, p, ρ, S, d] <;> ring)

/-- **Kersting's equation (15)**: the twelve semitones add up to the octave. -/
theorem sum_ρ (f : ℕ → ℝ) (O : ℝ) : ∑ k ∈ Finset.range 12, ρ f O k = O := by
  simp [Finset.sum_range_succ, ρ, S]; ring

/-- The scale notes rise strictly under (S2). -/
lemma mono (f : ℕ → ℝ) (O : ℝ) (hS2 : ∀ k ≤ 11, 0 < ρ f O k) {a b : ℕ} (hab : a < b)
    (hb : b ≤ 12) : s f O (p a) < s f O (p b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := step_eq f O (i := b) (by omega)
    have hpos := hS2 (p b) (p_le (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · linarith [ih h (by omega)]
    · subst h; linarith

/-- **Kersting's Theorem 3.** For any eleven fifths `f 1, …, f 11` and octave `O` whose
semitones `ρ_0, …, ρ_11` are all positive (his condition (S2)):

1. for `k = 1, …, 11`, the `k`th stacked fifth comes down exactly `d(k) = ⌊7k/12⌋`
   octaves (`b(k) = d(k)`), landing at `s_k`, strictly inside the octave;
2. the notes are ordered by chromatic position: note `k` is scale note `p(k) = 7k mod 12`;
3. the step from scale note `i` to `i + 1` is the semitone `ρ_{p(i)}`;
4. the twelve semitones add up to the octave. -/
theorem kersting_three (f : ℕ → ℝ) (O : ℝ) (hS2 : ∀ k ≤ 11, 0 < ρ f O k) :
    (∀ k, 1 ≤ k → k ≤ 11 →
      ⌊S f k / O⌋ = (d k : ℤ) ∧ 0 < s f O k ∧ s f O k < O) ∧
    (∀ j ≤ 11, ∀ k ≤ 11, s f O j < s f O k ↔ p j < p k) ∧
    (∀ i ≤ 11, s f O (p (i + 1)) - s f O (p i) = ρ f O (p i)) ∧
    ∑ k ∈ Finset.range 12, ρ f O k = O := by
  have hO : 0 < O := by
    rw [← sum_ρ f O]
    exact Finset.sum_pos (fun k hk => hS2 k (by simp at hk; omega)) (by simp)
  have h0 : s f O (p 0) = 0 := by simp [s, p, S, d]
  have h12 : s f O (p 12) = O := by simp [s, p]
  have hs : ∀ k ≤ 11, s f O k = s f O (p (p k)) := fun k hk => by rw [p_p (by omega)]
  refine ⟨fun k hk1 hk => ?_, fun j hj k hk => ?_, fun i hi => step_eq f O hi, sum_ρ f O⟩
  · have hpk := p_le hk
    have hpk0 : 1 ≤ p k := by interval_cases k <;> decide
    have lo : 0 < s f O k := by
      rw [hs k hk, ← h0]; exact mono f O hS2 (by omega) (by omega)
    have hi : s f O k < O := by
      rw [hs k hk, ← h12]; exact mono f O hS2 (by omega) le_rfl
    refine ⟨?_, lo, hi⟩
    have hSk : S f k = s f O k + d k * O := by
      simp only [s, show k ≠ 12 by omega, ↓reduceIte]; ring
    rw [Int.floor_eq_iff, le_div_iff₀ hO, div_lt_iff₀ hO]
    push_cast
    constructor <;> nlinarith
  · rw [hs j hj, hs k hk]
    have hpj := p_le hj
    have hpk := p_le hk
    constructor
    · intro h
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hlt | heq
      · exact absurd h (not_lt.2 (mono f O hS2 hlt (by omega)).le)
      · rw [heq] at h; exact lt_irrefl _ h
    · intro h; exact mono f O hS2 h (by omega)

/-- **The fifths are determined by the scale**: two choices of fifths giving the same
reduced notes `s_1, …, s_11` are the same fifths. -/
theorem kersting_three_unique (f g : ℕ → ℝ) (O : ℝ) (h : ∀ k ≤ 11, s f O k = s g O k) :
    ∀ k, 1 ≤ k → k ≤ 11 → f k = g k := by
  have hS : ∀ k ≤ 11, S f k = S g k := fun k hk => by
    have := h k hk
    simp only [s, show k ≠ 12 by omega, ↓reduceIte] at this
    linarith
  intro k hk1 hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 := hS (j + 1) hk
  have e2 := hS j (by omega)
  simp only [S] at e1
  linarith

/-- **Every chromatic scale is Pythagorean-like (the converse of Theorem 3).** For any
octave `O` and any notes `0 = r 0 < r 1 < ⋯ < r 11 < r 12 = O`, there are fifths
`f 1, …, f 11`, all positive, satisfying (S2), whose scale notes are exactly `r 0, …, r 12`.
By `kersting_three_unique`, these fifths are unique. -/
theorem kersting_three_converse (O : ℝ) (r : ℕ → ℝ) (h0 : r 0 = 0) (h12 : r 12 = O)
    (hr : ∀ i < 12, r i < r (i + 1)) :
    ∃ f : ℕ → ℝ, (∀ k, 1 ≤ k → k ≤ 11 → 0 < f k) ∧ (∀ k ≤ 11, 0 < ρ f O k) ∧
      ∀ i ≤ 12, s f O (p i) = r i := by
  have hm : ∀ a b, a < b → b ≤ 12 → r a < r b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
      · linarith [ih h (by omega), hr b (by omega)]
      · subst h; exact hr a (by omega)
  have hlo : ∀ a, a ≤ 12 → 0 ≤ r a := fun a ha => by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [h0]
    · linarith [hm 0 a h ha]
  have hhi : ∀ a, a < 12 → r a < O := fun a ha => by rw [← h12]; exact hm a 12 ha le_rfl
  set f : ℕ → ℝ := fun k => r (p k) - r (p (k - 1)) + ((d k : ℝ) - d (k - 1)) * O with hf
  have hS : ∀ k ≤ 11, S f k = r (p k) + d k * O := by
    intro k hk
    induction k with
    | zero => simp [S, p, d, h0]
    | succ k ih =>
      rw [show S f (k + 1) = S f k + f (k + 1) from rfl, ih (by omega)]
      simp only [hf, Nat.add_sub_cancel]
      ring
  have hsr : ∀ k ≤ 11, s f O k = r (p k) := fun k hk => by
    simp only [s, show k ≠ 12 by omega, ↓reduceIte, hS k hk]; ring
  have hall : ∀ i ≤ 12, s f O (p i) = r i := by
    intro i hi
    rcases (show i ≤ 11 ∨ i = 12 by omega) with h | rfl
    · rw [hsr _ (p_le h), p_p (by omega)]
    · simp [s, p, h12]
  refine ⟨f, fun k hk1 hk => ?_, fun k hk => ?_, hall⟩
  · interval_cases k <;> norm_num [hf, p, d] <;>
    linarith [
      hm 0 7 (by norm_num) (by norm_num), hm 2 9 (by norm_num) (by norm_num),
      hm 4 11 (by norm_num) (by norm_num), hm 1 8 (by norm_num) (by norm_num),
      hm 3 10 (by norm_num) (by norm_num), hlo 1 (by norm_num), hlo 2 (by norm_num),
      hlo 3 (by norm_num), hlo 4 (by norm_num), hlo 5 (by norm_num), hlo 6 (by norm_num),
      hlo 7 (by norm_num), hlo 8 (by norm_num), hlo 9 (by norm_num), hlo 10 (by norm_num),
      hlo 11 (by norm_num), hhi 0 (by norm_num), hhi 1 (by norm_num), hhi 2 (by norm_num),
      hhi 3 (by norm_num), hhi 4 (by norm_num), hhi 5 (by norm_num), hhi 6 (by norm_num),
      hhi 7 (by norm_num), hhi 8 (by norm_num), hhi 9 (by norm_num), hhi 10 (by norm_num),
      hhi 11 (by norm_num)]
  · have hpk := p_le hk
    have := step_eq f O (i := p k) hpk
    rw [p_p (by omega), hall _ (by omega), hsr k hk] at this
    rw [← this]
    linarith [hr (p k) (by omega)]

end Irregular

end Kersting

end TuningLean
