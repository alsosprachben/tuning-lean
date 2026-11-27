import Mathlib
import TuningLean.TwoStep

/-!
# The three-gap theorem, and the converse: two steps exactly in comma space

For an irrational interval with base-2 logarithm `α`, place the `N` notes `n α`
(`0 ≤ n < N`) on the octave circle. Let `u` be the note with the smallest upward comma
(the least `fract (k α)` for `0 < k < N`) and `v` the note with the smallest downward
comma (the greatest `fract (k α)`), and write `a = fract (u α)`, `b = 1 - fract (v α)`.

* `gap_a`, `gap_b`, `gap_ab`: the step up from note `n` to the next note is `a` when
  `n + u < N`, `b` when `v ≤ n`, and `a + b` otherwise.
* `le_sum`, `gaps_subset`, `gaps_two`, `gaps_three`: always `N ≤ u + v`; the step sizes
  are `{a, b}` when `N = u + v`, and the three distinct values `{a, b, a + b}` when
  `N < u + v`.
* `twoGap_iff_commaSpace`, `three_gap`: a circle has exactly two step sizes if and only
  if it is in comma space (`CommaSpace` in `TwoStep.lean`), and otherwise it has three.
-/

open Real

namespace TuningLean

namespace ThreeGap

/-- The pitch distance from note `n` up to note `k`, around the octave circle. -/
noncomputable def offset (α : ℝ) (n k : ℕ) : ℝ := Int.fract (((k : ℝ) - n) * α)

/-- `g` is the step from note `n` up to the next note of the circle of `N` notes. -/
def IsGap (α : ℝ) (N n : ℕ) (g : ℝ) : Prop :=
  (∃ s < N, s ≠ n ∧ offset α n s = g) ∧ ∀ k < N, k ≠ n → g ≤ offset α n k

/-- The set of step sizes of the sorted circle of `N` notes. -/
def gaps (α : ℝ) (N : ℕ) : Set ℝ := {g | ∃ n < N, IsGap α N n g}

/-- `u` has the smallest upward comma and `v` the smallest downward comma among the
notes `0 < k < N`. -/
structure Extremes (α : ℝ) (N u v : ℕ) : Prop where
  irr : Irrational α
  hu0 : 0 < u
  huN : u < N
  hv0 : 0 < v
  hvN : v < N
  hmin : ∀ k, 0 < k → k < N → Int.fract ((u : ℝ) * α) ≤ Int.fract ((k : ℝ) * α)
  hmax : ∀ k, 0 < k → k < N → Int.fract ((k : ℝ) * α) ≤ Int.fract ((v : ℝ) * α)

variable {α : ℝ}

/-- `j α` is never an integer for a nonzero integer `j`. -/
lemma mul_ne_int (hirr : Irrational α) {j : ℤ} (hj : j ≠ 0) (z : ℤ) : (j : ℝ) * α ≠ z := by
  intro e
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  apply (irrational_iff_ne_rational α).1 hirr z j
  · exact hj
  · rw [eq_div_iff hj']
    linarith [mul_comm (j : ℝ) α]

lemma fract_pos (hirr : Irrational α) {j : ℕ} (hj : 0 < j) : 0 < Int.fract ((j : ℝ) * α) := by
  rcases (Int.fract_nonneg ((j : ℝ) * α)).lt_or_eq with hp | hp
  · exact hp
  · exfalso
    apply mul_ne_int hirr (j := (j : ℤ)) (by omega) ⌊(j : ℝ) * α⌋
    have := Int.self_sub_floor ((j : ℝ) * α)
    rw [← hp] at this
    push_cast
    linarith

lemma fract_inj (hirr : Irrational α) {i j : ℕ}
    (e : Int.fract ((i : ℝ) * α) = Int.fract ((j : ℝ) * α)) : i = j := by
  by_contra hne
  apply mul_ne_int hirr (j := (i : ℤ) - j) (by omega) (⌊(i : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋)
  rw [← Int.self_sub_floor, ← Int.self_sub_floor] at e
  push_cast
  rw [sub_mul]
  linarith

/-- The offset to a different note is strictly between 0 and 1. -/
lemma offset_spec (hirr : Irrational α) {n k : ℕ} (hk : k ≠ n) :
    ∃ z : ℤ, offset α n k = ((k : ℝ) - n) * α - z ∧ 0 < offset α n k := by
  unfold offset
  refine ⟨⌊((k : ℝ) - n) * α⌋, (Int.self_sub_floor _).symm, ?_⟩
  rcases (Int.fract_nonneg (((k : ℝ) - n) * α)).lt_or_eq with hp | hp
  · exact hp
  · exfalso
    apply mul_ne_int hirr (j := (k : ℤ) - n) (by omega) ⌊((k : ℝ) - n) * α⌋
    have := Int.self_sub_floor (((k : ℝ) - n) * α)
    rw [← hp] at this
    push_cast
    linarith

namespace Extremes

variable {N u v : ℕ}

lemma a_pos (h : Extremes α N u v) : 0 < Int.fract ((u : ℝ) * α) := fract_pos h.irr h.hu0

lemma b_pos (_h : Extremes α N u v) : 0 < 1 - Int.fract ((v : ℝ) * α) := by
  linarith [Int.fract_lt_one ((v : ℝ) * α)]

/-- **No note comes closer to another than the extremes.** For `0 < j < N` and any
integer `z`, `j α - z` is at least `a` or at most `-b`. -/
lemma no_close (h : Extremes α N u v) {j : ℤ} (hj0 : 0 < j) (hjN : j < N) (z : ℤ) :
    Int.fract ((u : ℝ) * α) ≤ j * α - z ∨ (j : ℝ) * α - z ≤ -(1 - Int.fract ((v : ℝ) * α)) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj0.le
  have hk0 : 0 < k := by exact_mod_cast hj0
  have hkN : k < N := by exact_mod_cast hjN
  have h1 := h.hmin k hk0 hkN
  have h2 := h.hmax k hk0 hkN
  have hf := Int.self_sub_floor ((k : ℝ) * α)
  have hlt := Int.fract_lt_one ((k : ℝ) * α)
  push_cast
  rcases le_or_gt z ⌊(k : ℝ) * α⌋ with hz | hz
  · left
    have : (z : ℝ) ≤ ⌊(k : ℝ) * α⌋ := by exact_mod_cast hz
    linarith
  · right
    have : (⌊(k : ℝ) * α⌋ : ℝ) + 1 ≤ z := by exact_mod_cast hz
    linarith

/-- **The step is `a` when `n + u < N`**: the next note up is note `n + u`. -/
theorem gap_a (h : Extremes α N u v) {n : ℕ} (hn : n + u < N) :
    IsGap α N n (Int.fract ((u : ℝ) * α)) := by
  refine ⟨⟨n + u, hn, by have := h.hu0; omega, ?_⟩, fun k hk hkn => ?_⟩
  · unfold offset
    congr 1
    push_cast
    ring
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, ht, hpos⟩ := offset_spec h.irr hkn
    have hU := (Int.floor_add_fract ((u : ℝ) * α)).symm
    have hb := h.b_pos
    rcases lt_or_gt_of_ne hkn with hkl | hkg
    · have e : (((n : ℤ) + u - k : ℤ) : ℝ) * α - ((⌊(u : ℝ) * α⌋ - z : ℤ) : ℝ) =
          Int.fract ((u : ℝ) * α) - offset α n k := by
        rw [ht]; push_cast; linear_combination hU
      rcases h.no_close (j := (n : ℤ) + u - k) (by omega) (by omega) (⌊(u : ℝ) * α⌋ - z)
        with h1 | h1 <;> rw [e] at h1 <;> linarith
    · have e : (((k : ℤ) - n : ℤ) : ℝ) * α - (z : ℝ) = offset α n k := by
        rw [ht]; push_cast; ring
      rcases h.no_close (j := (k : ℤ) - n) (by omega) (by omega) z with h1 | h1 <;>
        rw [e] at h1 <;> linarith

/-- **The step is `b` when `v ≤ n`**: the next note up is note `n - v`. -/
theorem gap_b (h : Extremes α N u v) {n : ℕ} (hvn : v ≤ n) (hn : n < N) :
    IsGap α N n (1 - Int.fract ((v : ℝ) * α)) := by
  refine ⟨⟨n - v, by omega, by have := h.hv0; omega, ?_⟩, fun k hk hkn => ?_⟩
  · unfold offset
    rw [Nat.cast_sub hvn, show ((n : ℝ) - v - n) * α = -((v : ℝ) * α) by ring,
      Int.fract_neg (fract_pos h.irr h.hv0).ne']
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, ht, hpos⟩ := offset_spec h.irr hkn
    have hV := (Int.floor_add_fract ((v : ℝ) * α)).symm
    have ha := h.a_pos
    rcases lt_or_gt_of_ne hkn with hkl | hkg
    · have e : (((n : ℤ) - k : ℤ) : ℝ) * α - ((-z : ℤ) : ℝ) = -offset α n k := by
        rw [ht]; push_cast; ring
      rcases h.no_close (j := (n : ℤ) - k) (by omega) (by omega) (-z) with h1 | h1 <;>
        rw [e] at h1 <;> linarith
    · have e : (((k : ℤ) - n + v : ℤ) : ℝ) * α - ((z + ⌊(v : ℝ) * α⌋ + 1 : ℤ) : ℝ) =
          offset α n k - (1 - Int.fract ((v : ℝ) * α)) := by
        rw [ht]; push_cast; linear_combination hV
      rcases h.no_close (j := (k : ℤ) - n + v) (by omega) (by omega) (z + ⌊(v : ℝ) * α⌋ + 1)
        with h1 | h1 <;> rw [e] at h1 <;> linarith

/-- With at least three notes, the two extremes differ: `a + b < 1`. -/
lemma fract_lt (h : Extremes α N u v) (hN : 3 ≤ N) :
    Int.fract ((u : ℝ) * α) < Int.fract ((v : ℝ) * α) := by
  rcases (h.hmax u h.hu0 h.huN).lt_or_eq with hl | he
  · exact hl
  · exfalso
    have h1 := h.hmin 1 (by norm_num) (by omega)
    have h1' := h.hmax 1 (by norm_num) (by omega)
    have h2 := h.hmin 2 (by norm_num) (by omega)
    have h2' := h.hmax 2 (by norm_num) (by omega)
    have : Int.fract (((1 : ℕ) : ℝ) * α) = Int.fract (((2 : ℕ) : ℝ) * α) := by linarith
    exact absurd (fract_inj h.irr this) (by norm_num)

/-- **The step is `a + b` when `N ≤ n + u` and `n < v`**: the next note up is
note `n + u - v`. -/
theorem gap_ab (h : Extremes α N u v) {n : ℕ} (hun : N ≤ n + u) (hnv : n < v) :
    IsGap α N n (Int.fract ((u : ℝ) * α) + (1 - Int.fract ((v : ℝ) * α))) := by
  have hu0 := h.hu0; have huN := h.huN; have hv0 := h.hv0; have hvN := h.hvN
  have hN3 : 3 ≤ N := by
    by_contra hc
    omega
  have hlt3 := h.fract_lt hN3
  have huv : u ≠ v := by
    rintro rfl
    exact absurd hlt3 (lt_irrefl _)
  have hU := (Int.floor_add_fract ((u : ℝ) * α)).symm
  have hV := (Int.floor_add_fract ((v : ℝ) * α)).symm
  refine ⟨⟨n + u - v, by omega, by omega, ?_⟩, fun k hk hkn => ?_⟩
  · unfold offset
    rw [Nat.cast_sub (by omega), Int.fract_eq_iff]
    refine ⟨by linarith [h.a_pos, h.b_pos], by linarith, ⌊(u : ℝ) * α⌋ - ⌊(v : ℝ) * α⌋ - 1, ?_⟩
    push_cast
    linear_combination hU - hV
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, ht, hpos⟩ := offset_spec h.irr hkn
    rcases lt_or_gt_of_ne hkn with hkl | hkg
    · have e : (((k : ℤ) - n + v : ℤ) : ℝ) * α - ((z + ⌊(v : ℝ) * α⌋ + 1 : ℤ) : ℝ) =
          offset α n k - (1 - Int.fract ((v : ℝ) * α)) := by
        rw [ht]; push_cast; linear_combination hV
      rcases h.no_close (j := (k : ℤ) - n + v) (by omega) (by omega) (z + ⌊(v : ℝ) * α⌋ + 1)
        with h1 | h1 <;> rw [e] at h1 <;> linarith
    · have e : (((n : ℤ) + u - k : ℤ) : ℝ) * α - ((⌊(u : ℝ) * α⌋ - z : ℤ) : ℝ) =
          Int.fract ((u : ℝ) * α) - offset α n k := by
        rw [ht]; push_cast; linear_combination hU
      rcases h.no_close (j := (n : ℤ) + u - k) (by omega) (by omega) (⌊(u : ℝ) * α⌋ - z)
        with h1 | h1 <;> rw [e] at h1 <;> linarith

/-- **Always `N ≤ u + v`.** -/
theorem le_sum (h : Extremes α N u v) : N ≤ u + v := by
  by_contra hc
  rw [not_le] at hc
  have hU := (Int.floor_add_fract ((u : ℝ) * α)).symm
  have hV := (Int.floor_add_fract ((v : ℝ) * α)).symm
  have e : (((u : ℤ) + v : ℤ) : ℝ) * α - ((⌊(u : ℝ) * α⌋ + ⌊(v : ℝ) * α⌋ + 1 : ℤ) : ℝ) =
      Int.fract ((u : ℝ) * α) - (1 - Int.fract ((v : ℝ) * α)) := by
    push_cast; linear_combination hU + hV
  have := h.hu0
  rcases h.no_close (j := (u : ℤ) + v) (by omega) (by omega)
    (⌊(u : ℝ) * α⌋ + ⌊(v : ℝ) * α⌋ + 1) with h1 | h1 <;> rw [e] at h1 <;>
    linarith [h.a_pos, h.b_pos]

lemma a_ne_b (h : Extremes α N u v) :
    Int.fract ((u : ℝ) * α) ≠ 1 - Int.fract ((v : ℝ) * α) := by
  intro e
  have hU := (Int.floor_add_fract ((u : ℝ) * α)).symm
  have hV := (Int.floor_add_fract ((v : ℝ) * α)).symm
  apply mul_ne_int h.irr (j := (u : ℤ) + v) (by have := h.hu0; omega)
    (⌊(u : ℝ) * α⌋ + ⌊(v : ℝ) * α⌋ + 1)
  push_cast
  linear_combination hU + hV + e

lemma gap_unique {N n : ℕ} {g₁ g₂ : ℝ} (h₁ : IsGap α N n g₁) (h₂ : IsGap α N n g₂) :
    g₁ = g₂ := by
  obtain ⟨⟨s₁, hs₁, hn₁, e₁⟩, m₁⟩ := h₁
  obtain ⟨⟨s₂, hs₂, hn₂, e₂⟩, m₂⟩ := h₂
  exact le_antisymm (e₂ ▸ m₁ s₂ hs₂ hn₂) (e₁ ▸ m₂ s₁ hs₁ hn₁)

/-- **At most three step sizes**: every step is `a`, `b`, or `a + b`. -/
theorem gaps_subset (h : Extremes α N u v) :
    gaps α N ⊆ {Int.fract ((u : ℝ) * α), 1 - Int.fract ((v : ℝ) * α),
      Int.fract ((u : ℝ) * α) + (1 - Int.fract ((v : ℝ) * α))} := by
  rintro g ⟨n, hn, hg⟩
  by_cases c1 : n + u < N
  · exact Or.inl (gap_unique hg (h.gap_a c1))
  by_cases c2 : v ≤ n
  · exact Or.inr (Or.inl (gap_unique hg (h.gap_b c2 hn)))
  exact Or.inr (Or.inr (gap_unique hg (h.gap_ab (by omega) (by omega))))

/-- **Two step sizes when `N = u + v`.** -/
theorem gaps_two (h : Extremes α N u v) (hN : N = u + v) :
    gaps α N = {Int.fract ((u : ℝ) * α), 1 - Int.fract ((v : ℝ) * α)} := by
  have := h.hu0; have := h.huN; have := h.hv0; have := h.hvN
  ext g
  constructor
  · rintro ⟨n, hn, hg⟩
    by_cases c1 : n + u < N
    · exact Or.inl (gap_unique hg (h.gap_a c1))
    · exact Or.inr (gap_unique hg (h.gap_b (by omega) hn))
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, h.gap_a (by omega)⟩
    · exact ⟨N - 1, by omega, h.gap_b (by omega) (by omega)⟩

/-- **Three distinct step sizes when `N < u + v`.** -/
theorem gaps_three (h : Extremes α N u v) (hN : N < u + v) :
    gaps α N = {Int.fract ((u : ℝ) * α), 1 - Int.fract ((v : ℝ) * α),
      Int.fract ((u : ℝ) * α) + (1 - Int.fract ((v : ℝ) * α))} := by
  have := h.hu0; have := h.huN; have := h.hv0; have := h.hvN
  refine Set.Subset.antisymm h.gaps_subset ?_
  rintro g (rfl | rfl | rfl)
  · exact ⟨0, by omega, h.gap_a (by omega)⟩
  · exact ⟨N - 1, by omega, h.gap_b (by omega) (by omega)⟩
  · exact ⟨N - u, by omega, h.gap_ab (by omega) (by omega)⟩

/-! ### Two step sizes force the unimodular identity -/

/-- **`N = u + v` forces `u q = v p + 1`**, where `p` and `q` are the octave counts of the
two extremes (`a = u α - p`, `b = q - v α`). The proof finds, if `u q - v p ≥ 2`, a note
`0 < s < N` closer to the tonic than one of the extremes. -/
theorem unimodular (h : Extremes α N u v) (hN : N = u + v) {p q : ℕ}
    (hpu : Int.fract ((u : ℝ) * α) = u * α - p)
    (hqv : 1 - Int.fract ((v : ℝ) * α) = q - v * α) : u * q = v * p + 1 := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hu0 := h.hu0
  have hv0 := h.hv0
  obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = u * q - v * p := ⟨_, rfl⟩
  have hKr : (K : ℝ) = v * Int.fract ((u : ℝ) * α) + u * (1 - Int.fract ((v : ℝ) * α)) := by
    rw [hKdef, hpu, hqv]; push_cast; ring
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := by
      rw [hKr]
      have : (0 : ℝ) < u := by exact_mod_cast hu0
      have : (0 : ℝ) < v := by exact_mod_cast hv0
      positivity
    exact_mod_cast this
  suffices hK1 : K = 1 by
    zify
    linear_combination hKdef.symm.trans hK1
  by_contra hK1
  have hK2 : 2 ≤ K := by omega
  -- From an integer point `(s₀, r₀)` not mapped into `K ℤ²`, build a close note.
  have key : ∀ s₀ r₀ : ℤ,
      ¬ (K ∣ s₀ * q - r₀ * v ∧ K ∣ r₀ * u - s₀ * p) → False := by
    intro s₀ r₀ hnd
    set A₀ := s₀ * q - r₀ * v with hA₀
    set B₀ := r₀ * u - s₀ * p with hB₀
    set s := s₀ - (A₀ / K) * u - (B₀ / K) * v with hs
    set r := r₀ - (A₀ / K) * p - (B₀ / K) * q with hr
    have hA : s * q - r * v = A₀ % K := by
      rw [Int.emod_def, hs, hr, hA₀, hKdef]; ring
    have hB : r * u - s * p = B₀ % K := by
      rw [Int.emod_def, hs, hr, hB₀, hKdef]; ring
    have hA0 : 0 ≤ A₀ % K := Int.emod_nonneg _ hKpos.ne'
    have hB0 : 0 ≤ B₀ % K := Int.emod_nonneg _ hKpos.ne'
    have hAK : A₀ % K < K := Int.emod_lt_of_pos _ hKpos
    have hBK : B₀ % K < K := Int.emod_lt_of_pos _ hKpos
    have hAB : 0 < A₀ % K ∨ 0 < B₀ % K := by
      by_contra hc
      push Not at hc
      exact hnd ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
    have hKs : K * s = (A₀ % K) * u + (B₀ % K) * v := by
      rw [← hA, ← hB, hKdef]; ring
    have hs0 : 0 < s := by
      have : 0 < (A₀ % K) * u + (B₀ % K) * v := by
        rcases hAB with h1 | h1 <;> nlinarith
      rw [← hKs] at this
      exact pos_of_mul_pos_right this hKpos.le
    have hsN : s < N := by
      have : K * s < K * (u + v) := by rw [hKs]; nlinarith
      have := lt_of_mul_lt_mul_left this hKpos.le
      rw [hN]; push_cast; exact this
    -- `K (s α - r) = A a - B b`
    have hx : (K : ℝ) * (s * α - r) =
        ((A₀ % K : ℤ) : ℝ) * Int.fract ((u : ℝ) * α) -
          ((B₀ % K : ℤ) : ℝ) * (1 - Int.fract ((v : ℝ) * α)) := by
      rw [hpu, hqv, ← hA, ← hB, hKdef]; push_cast; ring
    have hKr0 : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hAr0 : (0 : ℝ) ≤ ((A₀ % K : ℤ) : ℝ) := by exact_mod_cast hA0
    have hBr0 : (0 : ℝ) ≤ ((B₀ % K : ℤ) : ℝ) := by exact_mod_cast hB0
    have hArK : ((A₀ % K : ℤ) : ℝ) ≤ K - 1 := by
      have : A₀ % K ≤ K - 1 := by omega
      exact_mod_cast this
    have hBrK : ((B₀ % K : ℤ) : ℝ) ≤ K - 1 := by
      have : B₀ % K ≤ K - 1 := by omega
      exact_mod_cast this
    rcases h.no_close hs0 hsN r with h1 | h1
    · have e1 : (K : ℝ) * Int.fract ((u : ℝ) * α) ≤ K * (s * α - r) :=
        mul_le_mul_of_nonneg_left h1 hKr0.le
      have e2 : ((A₀ % K : ℤ) : ℝ) * Int.fract ((u : ℝ) * α) ≤
          (K - 1) * Int.fract ((u : ℝ) * α) := mul_le_mul_of_nonneg_right hArK ha.le
      have e3 : 0 ≤ ((B₀ % K : ℤ) : ℝ) * (1 - Int.fract ((v : ℝ) * α)) :=
        mul_nonneg hBr0 hb.le
      linarith
    · have e1 : (K : ℝ) * (s * α - r) ≤ K * -(1 - Int.fract ((v : ℝ) * α)) :=
        mul_le_mul_of_nonneg_left h1 hKr0.le
      have e2 : ((B₀ % K : ℤ) : ℝ) * (1 - Int.fract ((v : ℝ) * α)) ≤
          (K - 1) * (1 - Int.fract ((v : ℝ) * α)) := mul_le_mul_of_nonneg_right hBrK hb.le
      have e3 : 0 ≤ ((A₀ % K : ℤ) : ℝ) * Int.fract ((u : ℝ) * α) := mul_nonneg hAr0 ha.le
      linarith
  by_cases c1 : K ∣ (q : ℤ) ∧ K ∣ (p : ℤ)
  · by_cases c2 : K ∣ (v : ℤ) ∧ K ∣ (u : ℤ)
    · have h1 : K * K ∣ (u : ℤ) * q := mul_dvd_mul c2.2 c1.1
      have h2 : K * K ∣ (v : ℤ) * p := mul_dvd_mul c2.1 c1.2
      have h3' : K * K ∣ (u : ℤ) * q - v * p := dvd_sub h1 h2
      rw [← hKdef] at h3'
      have h3 : K * K ∣ K * 1 := by rw [mul_one]; exact h3'
      have h4 : K ∣ 1 := (mul_dvd_mul_iff_left hKpos.ne').1 h3
      have := Int.le_of_dvd one_pos h4
      omega
    · exact key 0 1 (fun ⟨h1, h2⟩ => c2 ⟨by simpa using h1, by simpa using h2⟩)
  · exact key 1 0 (fun ⟨h1, h2⟩ => c1 ⟨by simpa using h1, by simpa using h2⟩)

/-- **A two-step circle satisfies `TwoStep`**, with the extremes as its records. -/
theorem twoStep_of_twoGap (h : Extremes α N u v) (hN : N = u + v) (h0 : 0 < α) :
    TwoStep α N (⌊(u : ℝ) * α⌋₊ + (⌊(v : ℝ) * α⌋₊ + 1)) u ⌊(u : ℝ) * α⌋₊ v
      (⌊(v : ℝ) * α⌋₊ + 1) := by
  have hu0 := h.hu0
  have hv0 := h.hv0
  have huα : 0 ≤ (u : ℝ) * α := by positivity
  have hvα : 0 ≤ (v : ℝ) * α := by positivity
  have hpu : Int.fract ((u : ℝ) * α) = u * α - (⌊(u : ℝ) * α⌋₊ : ℕ) := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [Nat.floor_le huα], by linarith [Nat.lt_floor_add_one ((u : ℝ) * α)],
      (⌊(u : ℝ) * α⌋₊ : ℤ), by push_cast; ring⟩
  have hfv : Int.fract ((v : ℝ) * α) = v * α - (⌊(v : ℝ) * α⌋₊ : ℕ) := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [Nat.floor_le hvα], by linarith [Nat.lt_floor_add_one ((v : ℝ) * α)],
      (⌊(v : ℝ) * α⌋₊ : ℤ), by push_cast; ring⟩
  have hqv : 1 - Int.fract ((v : ℝ) * α) = ((⌊(v : ℝ) * α⌋₊ + 1 : ℕ) : ℝ) - v * α := by
    rw [hfv]; push_cast; ring
  have huni := h.unimodular hN hpu hqv
  refine ⟨hN, rfl, hu0, hv0, ?_, ?_, ?_⟩
  · rw [hN]
    zify at huni ⊢
    linear_combination huni
  · refine lt_of_le_of_ne (Nat.floor_le huα) fun e => ?_
    exact mul_ne_int h.irr (j := (u : ℤ)) (by omega) (⌊(u : ℝ) * α⌋₊ : ℤ) (by push_cast; linarith)
  · push_cast
    exact Nat.lt_floor_add_one _

end Extremes

/-! ### Every `TwoStep` circle is in comma space -/

lemma TwoStep.hu_cross {N D m d m' d' : ℕ} (h : TwoStep α N D m d m' d') :
    m * d' = d * m' + 1 := by
  have hu := h.hu
  rw [h.hN, h.hD] at hu
  zify at hu ⊢
  linear_combination hu

/-- **Every two-step circle is in comma space**: its records trace back, by undoing one
step at a time, to the 2-note circle. -/
theorem TwoStep.toCommaSpace (_h0 : 0 < α) (h1 : α < 1) :
    ∀ N D m d m' d' : ℕ, TwoStep α N D m d m' d' → CommaSpace α N D m d m' d' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro D m d m' d' h
    have hc := TwoStep.hu_cross h
    obtain ⟨hN, hD, hm, hm', -, ha, hb⟩ := h
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · have hdd : d ≤ d' := by
        by_contra hc'
        rw [not_le] at hc'
        nlinarith [Nat.mul_le_mul_right d hlt.le]
      have hpred : TwoStep α m' d' m d (m' - m) (d' - d) :=
        { hN := by omega
          hD := by omega
          hm := hm
          hm' := by omega
          hu := hc
          above := ha
          below := by
            rw [Nat.cast_sub hlt.le, Nat.cast_sub hdd, sub_mul]
            linarith }
      have hstep := (ih m' (by omega) _ _ _ _ _ hpred).stepBelow hb
      rw [hN, hD]
      exact hstep
    · subst heq
      have hdvd : m ∣ 1 := by
        have h2 : m ∣ m * d' := dvd_mul_right m d'
        rw [hc] at h2
        exact (Nat.dvd_add_right (dvd_mul_left m d)).1 h2
      have hm1 : m = 1 := Nat.dvd_one.1 hdvd
      subst hm1
      have hd0 : d = 0 := by
        have : (d : ℝ) < 1 := by push_cast at ha; linarith
        have : d < 1 := by exact_mod_cast this
        omega
      subst hd0
      have hd1 : d' = 1 := by omega
      subst hd1
      rw [hN, hD]
      exact CommaSpace.base
    · have hdd : d' ≤ d := by
        by_contra hc'
        rw [not_le] at hc'
        nlinarith [Nat.mul_le_mul_right d hgt.le]
      have hpred : TwoStep α m d (m - m') (d - d') m' d' :=
        { hN := by omega
          hD := by omega
          hm := by omega
          hm' := hm'
          hu := by
            zify [hgt.le, hdd]
            zify at hc
            linear_combination hc
          above := by
            rw [Nat.cast_sub hgt.le, Nat.cast_sub hdd, sub_mul]
            linarith
          below := hb }
      have hstep := (ih m (by omega) _ _ _ _ _ hpred).stepAbove ha
      rw [hN, hD]
      exact hstep

namespace Extremes

variable {N u v : ℕ}

/-- **Two step sizes exactly in comma space.** With `u`, `v` the extremes, `N = u + v`
(two step sizes) if and only if the circle is in comma space with records `u` and `v`. -/
theorem twoGap_iff_commaSpace (h : Extremes α N u v) (h0 : 0 < α) (h1 : α < 1) :
    N = u + v ↔ ∃ D d d', CommaSpace α N D u d v d' :=
  ⟨fun hN => ⟨_, _, _, TwoStep.toCommaSpace h0 h1 _ _ _ _ _ _ (h.twoStep_of_twoGap hN h0)⟩,
    fun ⟨_, _, _, hc⟩ => (hc.twoStep h0 h1).hN⟩

end Extremes

/-- The extremes exist for every circle of at least 2 notes. -/
lemma exists_extremes (hirr : Irrational α) {N : ℕ} (hN : 2 ≤ N) :
    ∃ u v, Extremes α N u v := by
  have hne : (Finset.Ioo 0 N).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨u, hu, humin⟩ :=
    (Finset.Ioo 0 N).exists_min_image (fun k : ℕ => Int.fract ((k : ℝ) * α)) hne
  obtain ⟨v, hv, hvmax⟩ :=
    (Finset.Ioo 0 N).exists_max_image (fun k : ℕ => Int.fract ((k : ℝ) * α)) hne
  rw [Finset.mem_Ioo] at hu hv
  exact ⟨u, v, hirr, hu.1, hu.2, hv.1, hv.2,
    fun k hk0 hkN => humin k (Finset.mem_Ioo.2 ⟨hk0, hkN⟩),
    fun k hk0 hkN => hvmax k (Finset.mem_Ioo.2 ⟨hk0, hkN⟩)⟩

/-- **The three-gap theorem, with the comma-space converse.** For an irrational interval
with `0 < α < 1` and any circle of `N ≥ 2` notes, there are positive `a ≠ b` such that the
step sizes of the sorted circle are either the two values `{a, b}` or the three values
`{a, b, a + b}`; and they are two exactly when the circle is in comma space. -/
theorem three_gap (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1) {N : ℕ} (hN : 2 ≤ N) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      (gaps α N = {a, b} ∨ gaps α N = {a, b, a + b}) ∧
      (gaps α N = {a, b} ↔ ∃ D m d m' d', CommaSpace α N D m d m' d') := by
  obtain ⟨u, v, h⟩ := exists_extremes hirr hN
  have ha := h.a_pos
  have hb := h.b_pos
  refine ⟨_, _, ha, hb, h.a_ne_b, ?_, ?_⟩
  · rcases (h.le_sum).lt_or_eq with hlt | heq
    · exact Or.inr (h.gaps_three hlt)
    · exact Or.inl (h.gaps_two heq)
  · constructor
    · intro hg
      rcases (h.le_sum).lt_or_eq with hlt | heq
      · exfalso
        have hmem : Int.fract ((u : ℝ) * α) + (1 - Int.fract ((v : ℝ) * α)) ∈ gaps α N := by
          rw [h.gaps_three hlt]; exact Or.inr (Or.inr rfl)
        rw [hg] at hmem
        rcases hmem with e | e
        · linarith
        · rw [Set.mem_singleton_iff] at e; linarith
      · obtain ⟨D, d, d', hc⟩ := (h.twoGap_iff_commaSpace h0 h1).1 heq
        exact ⟨D, u, d, v, d', hc⟩
    · rintro ⟨D, m, d, m', d', hc⟩
      -- the records of a comma-space circle are the extremes
      have ht := hc.twoStep h0 h1
      have hmN : m < N := by have := ht.hm'; rw [ht.hN]; omega
      have hm'N : m' < N := by have := ht.hm; rw [ht.hN]; omega
      have hmin := ht.smallest.2
      have hmax := ht.largest.2.1
      have e1 : Int.fract ((m : ℝ) * α) = Int.fract ((u : ℝ) * α) :=
        le_antisymm (hmin u h.hu0 h.huN) (h.hmin m ht.hm hmN)
      have e2 : Int.fract ((m' : ℝ) * α) = Int.fract ((v : ℝ) * α) :=
        le_antisymm (h.hmax m' ht.hm' hm'N) (hmax v h.hvN)
      have hu : m = u := fract_inj hirr e1
      have hv : m' = v := fract_inj hirr e2
      subst hu hv
      exact h.gaps_two ht.hN

end ThreeGap

end TuningLean
