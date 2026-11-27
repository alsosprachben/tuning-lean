/-
# The two-step structure of a circle of fifths

For a circle of `N` fifths spanning `D` octaves, write `α = log₂(3/2)` and measure each
note by the fractional part `fract (n α)` (its pitch within the octave, in octaves).

Suppose `N = m + m'`, `D = d + d'`, the unimodular identity `m D = d N + 1` holds, and the
circle's comma is small: `N |N α - D| < 1`. Here `m` (with `d` octaves) is the previous
above-1 record and `m'` (with `d'` octaves) is the previous below-1 record. Then:

* `fract_eq`, `pos_lt_iff`: the `n`th fifth sits at sorted position `n D mod N`.
* `pos_mul`: position `p` holds fifth number `p m mod N`, so the sorted circle is
  traversed by stepping `m` fifths modulo `N`.
* `step`: each step up the sorted circle goes from fifth `n` to fifth `(n + m) mod N`,
  no note lies in between, and the step is either the above-1 comma `m α - d` or the
  reciprocal below-1 comma `d' - m' α`.
* `floor_eq`, `octave`: the `n`th fifth spans `n D / N` octaves, and position `p` spans
  `p d mod D` octaves, so the octave counts step by `d` modulo `D`.
* `smallest`, `largest`: fifth `m` is the lowest note above the tonic (so `m` is
  the best above-1 comma below `N`), fifth `m'` is the highest note (the best below-1
  comma below `N`), and the step from it back up to the octave is `d' - m' α`.

`twoStep_12`, `twoStep_41`, `twoStep_53`, `twoStep_359`, `twoStep_665` apply this to
`α = log₂(3/2)`, using exact integer comparisons to bound `α`.

This is the three-gap theorem for the circles that matter here. It assumes the
unimodular data rather than deriving `m` and `m'` as records from `α` alone.
-/
import Mathlib

open Real

namespace TuningLean

/-- The hypotheses for a two-step circle of `N` fifths spanning `D` octaves, whose
previous above-1 record is `m` fifths over `d` octaves and whose previous below-1 record
is `m'` fifths over `d'` octaves. -/
structure TwoStep (α : ℝ) (N D m d m' d' : ℕ) : Prop where
  hN : N = m + m'
  hD : D = d + d'
  hm : 0 < m
  hm' : 0 < m'
  hu : m * D = d * N + 1
  hε : (N : ℝ) * |N * α - D| < 1

namespace TwoStep

variable {α : ℝ} {N D m d m' d' : ℕ}

lemma N_pos (h : TwoStep α N D m d m' d') : 0 < N := by
  have := h.hm; rw [h.hN]; omega

lemma one_lt_N (h : TwoStep α N D m d m' d') : 1 < N := by
  have := h.hm; have := h.hm'; rw [h.hN]; omega

lemma N_pos' (h : TwoStep α N D m d m' d') : (0 : ℝ) < N := by exact_mod_cast h.N_pos

/-- The unimodular identity, cast to the reals. -/
lemma hu' (h : TwoStep α N D m d m' d') : (m : ℝ) * D = d * N + 1 := by
  exact_mod_cast h.hu

/-- The companion identity for the below-1 record: `m' D + 1 = d' N`. -/
lemma hu_below (h : TwoStep α N D m d m' d') : m' * D + 1 = d' * N := by
  have hu := h.hu
  rw [h.hN, h.hD] at hu ⊢
  zify at hu ⊢
  linear_combination (-1 : ℤ) * hu

/-- Any multiple `k ε` of the circle's comma with `|k| ≤ N` stays below 1 in size. -/
lemma eps_bound (h : TwoStep α N D m d m' d') {k : ℝ} (hk : |k| ≤ N) :
    |k * (N * α - D)| < 1 := by
  rw [abs_mul]
  calc |k| * |N * α - D| ≤ N * |N * α - D| := by gcongr
    _ < 1 := h.hε

/-- For `0 < n < N`, the fifth `n` never lands on the tonic position. -/
lemma pos_ne_zero (h : TwoStep α N D m d m' d') {n : ℕ} (hn0 : 0 < n) (hn : n < N) :
    n * D % N ≠ 0 := by
  intro h0
  have hdvd : N ∣ n * D * m := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) m
  have e : n * D * m = n * (d * N) + n := by rw [mul_assoc, mul_comm D m, h.hu]; ring
  rw [e] at hdvd
  have h2 : N ∣ n * (d * N) := ⟨n * d, by ring⟩
  exact absurd (Nat.le_of_dvd hn0 ((Nat.dvd_add_right h2).1 hdvd)) (by omega)

/-- **The pitch of the `n`th fifth.** Its fractional part is
`(n D mod N + n ε) / N`, where `ε = N α - D`. -/
theorem fract_eq (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N) :
    Int.fract (n * α) = ((n * D % N : ℕ) + n * (N * α - D)) / N := by
  have hNr := h.N_pos'
  have hqr : n * D = N * (n * D / N) + n * D % N := (Nat.div_add_mod _ _).symm
  have hqr' : (n : ℝ) * D = N * (n * D / N : ℕ) + (n * D % N : ℕ) := by exact_mod_cast hqr
  have hnε : |(n : ℝ) * (N * α - D)| < 1 :=
    h.eps_bound (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; exact_mod_cast hn.le)
  have hlt : n * D % N < N := Nat.mod_lt _ h.N_pos
  have hltr : ((n * D % N : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hlt
  rw [Int.fract_eq_iff]
  refine ⟨?_, ?_, (n * D / N : ℕ), ?_⟩
  · apply div_nonneg _ hNr.le
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ (n * D % N : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (h.pos_ne_zero hpos hn)
      linarith [(abs_lt.1 hnε).1]
  · rw [div_lt_one hNr]
    linarith [(abs_lt.1 hnε).2]
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hqr'

/-- Distinct fifths below `N` sit at distinct positions. -/
lemma pos_inj (h : TwoStep α N D m d m' d') {k n : ℕ} (hk : k < N) (hn : n < N)
    (he : k * D % N = n * D % N) : k = n := by
  have h1 : k * D * m % N = n * D * m % N := by
    rw [Nat.mul_mod (k * D), he, ← Nat.mul_mod]
  have e1 : k * D * m = k + N * (k * d) := by rw [mul_assoc, mul_comm D m, h.hu]; ring
  have e2 : n * D * m = n + N * (n * d) := by rw [mul_assoc, mul_comm D m, h.hu]; ring
  rwa [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn] at h1

lemma fract_lt_of_pos_lt (h : TwoStep α N D m d m' d') {k n : ℕ} (hk : k < N) (hn : n < N)
    (hlt : k * D % N < n * D % N) : Int.fract (k * α) < Int.fract (n * α) := by
  rw [h.fract_eq hk, h.fract_eq hn, div_lt_div_iff_of_pos_right h.N_pos']
  have h1 : ((k * D % N : ℕ) : ℝ) + 1 ≤ (n * D % N : ℕ) := by exact_mod_cast hlt
  have hk' : (k : ℝ) < N := by exact_mod_cast hk
  have hn' : (n : ℝ) < N := by exact_mod_cast hn
  have hb := h.eps_bound (k := (n : ℝ) - k)
    (abs_le.2 ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)],
      by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩)
  have := (abs_lt.1 hb).1
  rw [sub_mul] at this
  linarith

/-- **Sorting the circle by pitch is sorting by position `n D mod N`.** -/
theorem pos_lt_iff (h : TwoStep α N D m d m' d') {k n : ℕ} (hk : k < N) (hn : n < N) :
    Int.fract (k * α) < Int.fract (n * α) ↔ k * D % N < n * D % N := by
  refine ⟨fun hlt => ?_, h.fract_lt_of_pos_lt hk hn⟩
  rcases lt_trichotomy (k * D % N) (n * D % N) with h1 | h1 | h1
  · exact h1
  · obtain rfl := h.pos_inj hk hn h1
    exact absurd hlt (lt_irrefl _)
  · exact absurd (h.fract_lt_of_pos_lt hn hk h1) (not_lt.2 hlt.le)

/-- **Stepping by `m`.** Sorted position `p` holds fifth number `p m mod N`. -/
theorem pos_mul (h : TwoStep α N D m d m' d') {p : ℕ} (hp : p < N) :
    p * m % N * D % N = p := by
  have e : p * m * D = p + N * (p * d) := by rw [mul_assoc, h.hu]; ring
  rw [Nat.mod_mul_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

/-- Adding `m` fifths moves up exactly one position. -/
lemma pos_succ (h : TwoStep α N D m d m' d') {n : ℕ} (htop : n * D % N + 1 < N) :
    (n + m) % N * D % N = n * D % N + 1 := by
  have e : (n + m) * D = (n * D + 1) + N * d := by rw [add_mul, h.hu]; ring
  rw [Nat.mod_mul_mod, e, Nat.add_mul_mod_self_left, Nat.add_mod,
    Nat.mod_eq_of_lt h.one_lt_N, Nat.mod_eq_of_lt htop]

/-- The above-1 comma in octaves: `(1 + m ε) / N = m α - d`. -/
lemma comma_above (h : TwoStep α N D m d m' d') :
    (1 + m * (N * α - D)) / N = m * α - d := by
  rw [div_eq_iff h.N_pos'.ne']
  linear_combination (-1 : ℝ) * h.hu'

/-- The reciprocal below-1 comma in octaves: `(1 - m' ε) / N = d' - m' α`. -/
lemma comma_below (h : TwoStep α N D m d m' d') :
    (1 - m' * (N * α - D)) / N = d' - m' * α := by
  have hN : (N : ℝ) = m + m' := by exact_mod_cast h.hN
  have hD : (D : ℝ) = d + d' := by exact_mod_cast h.hD
  rw [div_eq_iff h.N_pos'.ne']
  linear_combination (-1 : ℝ) * h.hu' - (D : ℝ) * hN + (N : ℝ) * hD

/-- **The two step sizes.** From any note `n` except the highest, the next note up the
sorted circle is fifth `(n + m) mod N`; no note lies strictly between them; and the step
is either the above-1 comma `m α - d` (when `n + m < N`) or the reciprocal below-1 comma
`d' - m' α` (when `n + m ≥ N`). -/
theorem step (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N)
    (htop : n * D % N + 1 < N) :
    (∀ k < N, ¬ (Int.fract (n * α) < Int.fract (k * α) ∧
        Int.fract (k * α) < Int.fract (((n + m) % N : ℕ) * α))) ∧
      ((n + m < N ∧ Int.fract (((n + m) % N : ℕ) * α) - Int.fract (n * α) = m * α - d) ∨
        (N ≤ n + m ∧
          Int.fract (((n + m) % N : ℕ) * α) - Int.fract (n * α) = d' - m' * α)) := by
  have hn' : (n + m) % N < N := Nat.mod_lt _ h.N_pos
  have hs := h.pos_succ htop
  refine ⟨fun k hk ⟨h1, h2⟩ => ?_, ?_⟩
  · rw [h.pos_lt_iff hn hk] at h1
    rw [h.pos_lt_iff hk hn', hs] at h2
    omega
  · rw [h.fract_eq hn', h.fract_eq hn, hs, div_sub_div_same]
    rcases lt_or_ge (n + m) N with hlt | hle
    · left
      refine ⟨hlt, ?_⟩
      rw [Nat.mod_eq_of_lt hlt, ← h.comma_above]
      push_cast
      ring_nf
    · right
      refine ⟨hle, ?_⟩
      have hNmm := h.hN
      have hv : (n + m) % N + m' = n := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
        omega
      have hv' : (((n + m) % N : ℕ) : ℝ) = n - m' := by
        have := congrArg (Nat.cast (R := ℝ)) hv
        push_cast at this
        linarith
      rw [hv', ← h.comma_below]
      push_cast
      ring_nf

/-- **The lowest note above the tonic is fifth `m`**, at the above-1 comma `m α - d`.
So `m` is the best above-1 comma among all circles smaller than `N`. -/
theorem smallest (h : TwoStep α N D m d m' d') :
    Int.fract (m * α) = m * α - d ∧
      ∀ k, 0 < k → k < N → Int.fract (m * α) ≤ Int.fract (k * α) := by
  have hmN : m < N := by have := h.hm'; rw [h.hN]; omega
  have hpos : m * D % N = 1 := by
    rw [h.hu, Nat.mul_comm d N, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h.one_lt_N]
  refine ⟨?_, fun k hk0 hk => ?_⟩
  · rw [h.fract_eq hmN, hpos, ← h.comma_above]
    push_cast
    ring_nf
  · by_contra hlt
    rw [not_le, h.pos_lt_iff hk hmN, hpos] at hlt
    exact h.pos_ne_zero hk0 hk (by omega)

/-- **The highest note is fifth `m'`**, and the step from it back up to the octave is
the reciprocal below-1 comma `d' - m' α`. So `m'` is the best below-1 comma among all
circles smaller than `N`. -/
theorem largest (h : TwoStep α N D m d m' d') :
    m' * D % N = N - 1 ∧
      (∀ k < N, Int.fract (k * α) ≤ Int.fract (m' * α)) ∧
      1 - Int.fract (m' * α) = d' - m' * α := by
  have hm'N : m' < N := by have := h.hm; rw [h.hN]; omega
  have hpos : m' * D % N = N - 1 := by
    have h1 : (m' * D + 1) % N = 0 := by rw [h.hu_below]; simp
    have h2 := Nat.mod_lt (m' * D) h.N_pos
    rw [Nat.add_mod, Nat.mod_eq_of_lt h.one_lt_N] at h1
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  refine ⟨hpos, fun k hk => ?_, ?_⟩
  · by_contra hlt
    rw [not_le, h.pos_lt_iff hm'N hk, hpos] at hlt
    have := Nat.mod_lt (k * D) h.N_pos
    omega
  · have hN0 : (N : ℝ) ≠ 0 := h.N_pos'.ne'
    rw [h.fract_eq hm'N, hpos, ← h.comma_below, Nat.cast_sub h.N_pos]
    field_simp
    ring

lemma D_pos (h : TwoStep α N D m d m' d') : 0 < D := by
  have hb := h.hu_below
  rw [h.hD]
  rcases Nat.eq_zero_or_pos d' with h0 | h0
  · rw [h0] at hb; simp at hb
  · omega

/-- **The octave count of the `n`th fifth**: `⌊n α⌋ = n D / N`. -/
theorem floor_eq (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N) :
    ⌊(n : ℝ) * α⌋ = ((n * D / N : ℕ) : ℤ) := by
  have hqr' : (n : ℝ) * D = N * (n * D / N : ℕ) + (n * D % N : ℕ) := by
    exact_mod_cast (Nat.div_add_mod (n * D) N).symm
  have hN0 : (N : ℝ) ≠ 0 := h.N_pos'.ne'
  have e : ((⌊(n : ℝ) * α⌋ : ℤ) : ℝ) = ((n * D / N : ℕ) : ℝ) := by
    rw [← Int.self_sub_fract, h.fract_eq hn]
    field_simp
    linear_combination hqr'
  have e' : ((⌊(n : ℝ) * α⌋ : ℤ) : ℝ) = (((n * D / N : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast]; exact e
  exact Int.cast_injective e'

/-- **Stepping the octave count by `d`.** Sorted position `p` holds fifth `p m mod N`,
which spans `p d mod D` octaves: the octave counts of the sorted circle increment by
`d` modulo `D`, as the fifth counts increment by `m` modulo `N`. -/
theorem octave (h : TwoStep α N D m d m' d') {p : ℕ} (hp : p < N) :
    ⌊((p * m % N : ℕ) : ℝ) * α⌋ = ((p * d % D : ℕ) : ℤ) := by
  have hn : p * m % N < N := Nat.mod_lt _ h.N_pos
  rw [h.floor_eq hn]
  congr 1
  have hpm : N * (p * m / N) + p * m % N = p * m := Nat.div_add_mod _ _
  have e1 : p * m % N * D + N * (p * m / N * D) = p + N * (p * d) := by
    have e0 : p * m * D = p + N * (p * d) := by rw [mul_assoc, h.hu]; ring
    rw [← e0]
    calc _ = (N * (p * m / N) + p * m % N) * D := by ring
      _ = p * m * D := by rw [hpm]
  have hq : p * m % N * D / N + p * m / N * D = p * d := by
    have e2 : (p * m % N * D + N * (p * m / N * D)) / N = (p + N * (p * d)) / N := by
      rw [e1]
    rwa [Nat.add_mul_div_left _ _ h.N_pos, Nat.add_mul_div_left _ _ h.N_pos,
      Nat.div_eq_of_lt hp, zero_add] at e2
  have hlt : p * m % N * D / N < D := by
    apply Nat.div_lt_of_lt_mul
    have := h.D_pos
    nlinarith
  rw [← hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

end TwoStep

/-! ## The circles of the article

Bounds on `α = log₂(3/2)` come from exact integer comparisons of powers of 2 and 3. -/

/-- If `2^(a+b) < 3^a` then `b/a < log₂(3/2)`. -/
lemma lt_log2_fifth {a b : ℕ} (ha : 0 < a) (h : 2 ^ (a + b) < 3 ^ a) :
    (b : ℝ) / a < logb 2 (3 / 2) := by
  have h1 : (2 : ℝ) ^ b < (3 / 2) ^ a := by
    rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add, add_comm]
    exact_mod_cast h
  have h2 := Real.log_lt_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Real.logb, div_lt_div_iff₀ ha' hl2]
  linarith [mul_comm (Real.log (3 / 2)) (a : ℝ)]

/-- If `3^a < 2^(a+b)` then `log₂(3/2) < b/a`. -/
lemma log2_fifth_lt {a b : ℕ} (ha : 0 < a) (h : 3 ^ a < 2 ^ (a + b)) :
    logb 2 (3 / 2) < (b : ℝ) / a := by
  have h1 : (3 / 2 : ℝ) ^ a < 2 ^ b := by
    rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add, add_comm]
    exact_mod_cast h
  have h2 := Real.log_lt_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Real.logb, div_lt_div_iff₀ hl2 ha']
  linarith [mul_comm (Real.log (3 / 2)) (a : ℝ)]

set_option exponentiation.threshold 30000 in
/-- `389/665 < log₂(3/2) < 9126/15601`. -/
lemma log2_fifth_bounds :
    (389 : ℝ) / 665 < logb 2 (3 / 2) ∧ logb 2 (3 / 2) < (9126 : ℝ) / 15601 := by
  have lo := lt_log2_fifth (a := 665) (b := 389) (by norm_num) (by norm_num)
  have hi := log2_fifth_lt (a := 15601) (b := 9126) (by norm_num) (by norm_num)
  push_cast at lo hi
  exact ⟨lo, hi⟩

/-- The 12-note circle: steps of 7 fifths, with the limma and apotome as its steps
(the 7-comma above 1 and the 5-comma below 1). -/
theorem twoStep_12 : TwoStep (logb 2 (3 / 2)) 12 7 7 4 5 3 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have : |(12 : ℝ) * logb 2 (3 / 2) - 7| < 1 / 12 := abs_lt.2 ⟨by linarith, by linarith⟩
  push_cast
  linarith

/-- The 41-note circle (comma below 1): steps of 12 fifths, with the 12-comma and the
29-comma as its steps. -/
theorem twoStep_41 : TwoStep (logb 2 (3 / 2)) 41 24 12 7 29 17 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have : |(41 : ℝ) * logb 2 (3 / 2) - 24| < 1 / 41 := abs_lt.2 ⟨by linarith, by linarith⟩
  push_cast
  linarith

/-- The 53-note circle: steps of 12 fifths, with the Pythagorean comma (12 fifths) and
the 41-comma as its steps. -/
theorem twoStep_53 : TwoStep (logb 2 (3 / 2)) 53 31 12 7 41 24 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have : |(53 : ℝ) * logb 2 (3 / 2) - 31| < 1 / 53 := abs_lt.2 ⟨by linarith, by linarith⟩
  push_cast
  linarith

/-- The 359-note circle: steps of 53 fifths, with the 53-comma and the 306-comma as
its steps. -/
theorem twoStep_359 : TwoStep (logb 2 (3 / 2)) 359 210 53 31 306 179 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have : |(359 : ℝ) * logb 2 (3 / 2) - 210| < 1 / 359 :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  push_cast
  linarith

/-- The 665-note circle: steps of 359 fifths, with the 359-comma and the 306-comma as
its steps. -/
theorem twoStep_665 : TwoStep (logb 2 (3 / 2)) 665 389 359 210 306 179 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have : |(665 : ℝ) * logb 2 (3 / 2) - 389| < 1 / 665 :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  push_cast
  linarith

/-- **Example: the sorted 53-note circle.** Fifth 12 is the lowest note above the tonic,
at the Pythagorean comma; and from every note but the highest, the next note up is 12
fifths further round, by a step of either the Pythagorean comma `12 α - 7` or the
41-comma `24 - 41 α`. -/
example : Int.fract ((12 : ℕ) * logb 2 (3 / 2)) = 12 * logb 2 (3 / 2) - 7 := by
  have := twoStep_53.smallest.1
  push_cast at this ⊢
  exact this

/-- **Example: octave stepping in the 53-note circle.** Position 5 holds fifth
`5 · 12 mod 53 = 7`, which spans `5 · 7 mod 31 = 4` octaves. -/
example : ⌊((7 : ℕ) : ℝ) * logb 2 (3 / 2)⌋ = 4 := by
  have := twoStep_53.octave (p := 5) (by norm_num)
  norm_num at this ⊢
  exact this

end TuningLean
