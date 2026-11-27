/-
# The two-step structure of the circles of comma space

For an interval with base-2 logarithm `α` (for the fifth, `α = log₂(3/2)`), a circle of
`N` intervals spans about `D` octaves, and each note is measured by its pitch within the
octave, `fract (n α)`, in octaves.

`TwoStep α N D m d m' d'` says: `N = m + m'`, `D = d + d'`, the unimodular identity
`m D = d N + 1` holds, the comma of `m` intervals over `d` octaves is above 1/1
(`d < m α`), and the comma of `m'` intervals over `d'` octaves is below 1/1
(`m' α < d'`). Under those hypotheses:

* `fract_eq`, `pos_lt_iff`: the `n`th note sits at sorted position `n D mod N`.
* `pos_mul`: position `p` holds note number `p m mod N`, so the sorted circle is
  traversed by stepping `m` intervals modulo `N`.
* `step`: each step up the sorted circle goes from note `n` to note `(n + m) mod N`,
  no note lies in between, and the step is either the above-1 comma `m α - d` or the
  reciprocal below-1 comma `d' - m' α`.
* `floor_eq`, `octave`: the `n`th note spans `n D / N` octaves, and position `p` spans
  `p d mod D` octaves, so the octave counts step by `d` modulo `D`.
* `smallest`, `largest`: note `m` is the lowest note above the tonic (the best above-1
  comma below `N`), note `m'` is the highest note (the best below-1 comma below `N`),
  and the step from it back up to the octave is `d' - m' α`.

`CommaSpace α` generates every such circle from the 2-note circle: whichever side of
1/1 a circle's comma falls on, it becomes the new record on that side, and the next
circle is the sum of the two records. `CommaSpace.twoStep` proves that every circle of
comma space has the two-step structure, for any `0 < α < 1`, and `CommaSpace.next` that
comma space never ends when `α` is irrational. For the fifth this gives the circles
2, 3, 5, 7, 12, 17, 29, 41, 53, 94, 147, 200, 253, 306, 359, 665, …
(`commaSpace_12`, …, `commaSpace_665`).

Not covered: that every circle *outside* comma space has three step sizes (the rest of
the three-gap theorem).
-/
import Mathlib
import TuningLean.EqualPythagorean

open Real

namespace TuningLean

/-- The hypotheses for a two-step circle of `N` intervals spanning `D` octaves, whose
previous above-1 record is `m` intervals over `d` octaves and whose previous below-1
record is `m'` intervals over `d'` octaves. -/
structure TwoStep (α : ℝ) (N D m d m' d' : ℕ) : Prop where
  hN : N = m + m'
  hD : D = d + d'
  hm : 0 < m
  hm' : 0 < m'
  hu : m * D = d * N + 1
  above : (d : ℝ) < m * α
  below : (m' : ℝ) * α < d'

/-- The pitch at sorted position `p`: `(p + n ε) / N`, where `n = p m mod N` is the note
at that position and `ε = N α - D` is the circle's comma in octaves. -/
noncomputable def stepPitch (α : ℝ) (N D m p : ℕ) : ℝ :=
  ((p : ℝ) + ((p * m % N : ℕ) : ℝ) * (N * α - D)) / N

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

/-- For `0 < n < N`, the note `n` never lands on the tonic position. -/
lemma pos_ne_zero (h : TwoStep α N D m d m' d') {n : ℕ} (hn0 : 0 < n) (hn : n < N) :
    n * D % N ≠ 0 := by
  intro h0
  have hdvd : N ∣ n * D * m := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) m
  have e : n * D * m = n * (d * N) + n := by rw [mul_assoc, mul_comm D m, h.hu]; ring
  rw [e] at hdvd
  have h2 : N ∣ n * (d * N) := ⟨n * d, by ring⟩
  exact absurd (Nat.le_of_dvd hn0 ((Nat.dvd_add_right h2).1 hdvd)) (by omega)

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

/-- `(n + m) mod N + m' = n` when `n < N ≤ n + m`. -/
lemma wrap_sub (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N) (hle : N ≤ n + m) :
    (((n + m) % N : ℕ) : ℝ) = n - m' := by
  have hNmm := h.hN
  have hv : (n + m) % N + m' = n := by
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    omega
  have := congrArg (Nat.cast (R := ℝ)) hv
  push_cast at this
  linarith

/-- Each step up the sorted positions is one of the two commas. -/
lemma pitch_succ (h : TwoStep α N D m d m' d') (p : ℕ) :
    stepPitch α N D m (p + 1) - stepPitch α N D m p = m * α - d ∨
      stepPitch α N D m (p + 1) - stepPitch α N D m p = d' - m' * α := by
  have hstep : (p + 1) * m % N = (p * m % N + m) % N := by
    rw [add_mul, one_mul, Nat.mod_add_mod]
  have hn : p * m % N < N := Nat.mod_lt _ h.N_pos
  unfold stepPitch
  rw [hstep, div_sub_div_same]
  rcases lt_or_ge (p * m % N + m) N with hlt | hle
  · left
    rw [Nat.mod_eq_of_lt hlt, ← h.comma_above]
    push_cast
    ring_nf
  · right
    rw [h.wrap_sub hn hle, ← h.comma_below]
    push_cast
    ring_nf

/-- Both commas are positive steps, so pitch strictly increases with position. -/
lemma pitch_strictMono (h : TwoStep α N D m d m' d') : StrictMono (stepPitch α N D m) := by
  refine strictMono_nat_of_lt_succ fun p => ?_
  rcases h.pitch_succ p with e | e
  · linarith [h.above]
  · linarith [h.below]

lemma pitch_zero : stepPitch α N D m 0 = 0 := by simp [stepPitch]

lemma pitch_N (h : TwoStep α N D m d m' d') : stepPitch α N D m N = 1 := by
  simp [stepPitch, Nat.mul_mod_right, h.N_pos'.ne']

lemma mul_pos_eq (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N) :
    n * D % N * m % N = n := by
  have e : n * D * m = n + N * (n * d) := by rw [mul_assoc, mul_comm D m, h.hu]; ring
  rw [Nat.mod_mul_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]

lemma pitch_pos (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N) :
    stepPitch α N D m (n * D % N) = ((n * D % N : ℕ) + n * (N * α - D)) / N := by
  unfold stepPitch
  rw [h.mul_pos_eq hn]

/-- **The pitch of the `n`th note.** Its fractional part is
`(n D mod N + n ε) / N`, where `ε = N α - D`. -/
theorem fract_eq (h : TwoStep α N D m d m' d') {n : ℕ} (hn : n < N) :
    Int.fract (n * α) = ((n * D % N : ℕ) + n * (N * α - D)) / N := by
  have hqr' : (n : ℝ) * D = N * (n * D / N : ℕ) + (n * D % N : ℕ) := by
    exact_mod_cast (Nat.div_add_mod (n * D) N).symm
  have hlt : n * D % N < N := Nat.mod_lt _ h.N_pos
  have h0 : 0 ≤ stepPitch α N D m (n * D % N) := by
    have := h.pitch_strictMono.monotone (Nat.zero_le (n * D % N))
    rwa [pitch_zero] at this
  have h1 : stepPitch α N D m (n * D % N) < 1 := by
    have := h.pitch_strictMono hlt
    rwa [h.pitch_N] at this
  have hN0 : (N : ℝ) ≠ 0 := h.N_pos'.ne'
  rw [← h.pitch_pos hn, Int.fract_eq_iff]
  refine ⟨h0, h1, (n * D / N : ℕ), ?_⟩
  rw [h.pitch_pos hn, Int.cast_natCast]
  field_simp
  linear_combination hqr'

/-- **Sorting the circle by pitch is sorting by position `n D mod N`.** -/
theorem pos_lt_iff (h : TwoStep α N D m d m' d') {k n : ℕ} (hk : k < N) (hn : n < N) :
    Int.fract (k * α) < Int.fract (n * α) ↔ k * D % N < n * D % N := by
  rw [h.fract_eq hk, h.fract_eq hn, ← h.pitch_pos hk, ← h.pitch_pos hn]
  exact h.pitch_strictMono.lt_iff_lt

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
      rw [h.wrap_sub hn hle, ← h.comma_below]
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

/-- If the circle's own comma is above 1/1, it becomes the new above-1 record. -/
theorem next_above (h : TwoStep α N D m d m' d') (ha : (D : ℝ) < N * α) :
    TwoStep α (N + m') (D + d') N D m' d' where
  hN := rfl
  hD := rfl
  hm := h.N_pos
  hm' := h.hm'
  hu := by
    have hu := h.hu
    rw [h.hN, h.hD] at hu ⊢
    zify at hu ⊢
    linear_combination hu
  above := ha
  below := h.below

/-- If the circle's own comma is below 1/1, it becomes the new below-1 record. -/
theorem next_below (h : TwoStep α N D m d m' d') (hb : (N : ℝ) * α < D) :
    TwoStep α (m + N) (d + D) m d N D where
  hN := rfl
  hD := rfl
  hm := h.hm
  hm' := h.N_pos
  hu := by rw [mul_add, mul_add, h.hu]; ring
  above := h.above
  below := hb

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

/-! ## Comma space -/

/-- **Comma space.** The circles generated from the 2-note circle (1 interval over 0
octaves above 1/1, 1 interval over 1 octave below 1/1): whichever side of 1/1 a circle's
comma falls on, it becomes the new record on that side, and the next circle is the sum
of the two records. Indices: `N D m d m' d'` as in `TwoStep`. -/
inductive CommaSpace (α : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | base : CommaSpace α 2 1 1 0 1 1
  | stepAbove {N D m d m' d' : ℕ} : CommaSpace α N D m d m' d' → (D : ℝ) < N * α →
      CommaSpace α (N + m') (D + d') N D m' d'
  | stepBelow {N D m d m' d' : ℕ} : CommaSpace α N D m d m' d' → (N : ℝ) * α < D →
      CommaSpace α (m + N) (d + D) m d N D

namespace CommaSpace

variable {α : ℝ} {N D m d m' d' : ℕ}

/-- **Every circle of comma space has the two-step structure**, for any interval with
`0 < α < 1`. -/
theorem twoStep (h0 : 0 < α) (h1 : α < 1) (h : CommaSpace α N D m d m' d') :
    TwoStep α N D m d m' d' := by
  induction h with
  | base => exact ⟨rfl, rfl, by norm_num, by norm_num, by norm_num,
      by simpa using h0, by simpa using h1⟩
  | stepAbove _ ha ih => exact ih.next_above ha
  | stepBelow _ hb ih => exact ih.next_below hb

/-- A circle of an irrational interval never closes exactly on octaves. -/
lemma mul_ne (hirr : Irrational α) {N D : ℕ} (hN : 0 < N) : (N : ℝ) * α ≠ D := by
  intro e
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply (irrational_iff_ne_rational α).1 hirr D N
  · exact_mod_cast hN.ne'
  · push_cast
    rw [eq_div_iff hN']
    linarith [mul_comm (N : ℝ) α]

/-- **Comma space never ends** for an irrational interval: every circle's comma is
strictly above or below 1/1, so one of the two rules always produces a larger circle. -/
theorem next (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (h : CommaSpace α N D m d m' d') :
    CommaSpace α (N + m') (D + d') N D m' d' ∨ CommaSpace α (m + N) (d + D) m d N D := by
  rcases lt_or_gt_of_ne (mul_ne hirr (h.twoStep h0 h1).N_pos) with hlt | hgt
  · exact Or.inr (h.stepBelow hlt)
  · exact Or.inl (h.stepAbove hgt)

end CommaSpace

/-! ## Comma space of the fifth -/

lemma log2_fifth_pos : 0 < logb 2 (3 / 2) := by
  have := log2_fifth_bounds.1; linarith

lemma log2_fifth_lt_one : logb 2 (3 / 2) < 1 := by
  have := log2_fifth_bounds.2; linarith

/-- Every circle in the comma space of the fifth has the two-step structure. -/
theorem CommaSpace.twoStep_fifth {N D m d m' d' : ℕ}
    (h : CommaSpace (logb 2 (3 / 2)) N D m d m' d') :
    TwoStep (logb 2 (3 / 2)) N D m d m' d' :=
  h.twoStep log2_fifth_pos log2_fifth_lt_one

/-- The comma space of the fifth never ends. -/
theorem CommaSpace.next_fifth {N D m d m' d' : ℕ}
    (h : CommaSpace (logb 2 (3 / 2)) N D m d m' d') :
    CommaSpace (logb 2 (3 / 2)) (N + m') (D + d') N D m' d' ∨
      CommaSpace (logb 2 (3 / 2)) (m + N) (d + D) m d N D :=
  h.next log2_fifth_irrational log2_fifth_pos log2_fifth_lt_one

/-- The 12-note circle is in the comma space of the fifth: 2 → 3 → 5 → 7 → 12. -/
theorem commaSpace_12 : CommaSpace (logb 2 (3 / 2)) 12 7 7 4 5 3 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  have c3 : CommaSpace (logb 2 (3 / 2)) 3 2 2 1 1 1 :=
    CommaSpace.base.stepAbove (by push_cast; linarith)
  have c5 : CommaSpace (logb 2 (3 / 2)) 5 3 2 1 3 2 := c3.stepBelow (by push_cast; linarith)
  have c7 : CommaSpace (logb 2 (3 / 2)) 7 4 2 1 5 3 := c5.stepBelow (by push_cast; linarith)
  exact c7.stepAbove (by push_cast; linarith)

/-- The 41-note circle (comma below 1/1): 12 → 17 → 29 → 41. -/
theorem commaSpace_41 : CommaSpace (logb 2 (3 / 2)) 41 24 12 7 29 17 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  have c17 : CommaSpace (logb 2 (3 / 2)) 17 10 12 7 5 3 :=
    commaSpace_12.stepAbove (by push_cast; linarith)
  have c29 : CommaSpace (logb 2 (3 / 2)) 29 17 12 7 17 10 :=
    c17.stepBelow (by push_cast; linarith)
  exact c29.stepBelow (by push_cast; linarith)

/-- The 53-note circle: 41 → 53. -/
theorem commaSpace_53 : CommaSpace (logb 2 (3 / 2)) 53 31 12 7 41 24 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  exact commaSpace_41.stepBelow (by push_cast; linarith)

/-- The 359-note circle: 53 → 94 → 147 → 200 → 253 → 306 → 359. -/
theorem commaSpace_359 : CommaSpace (logb 2 (3 / 2)) 359 210 53 31 306 179 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  have c94 : CommaSpace (logb 2 (3 / 2)) 94 55 53 31 41 24 :=
    commaSpace_53.stepAbove (by push_cast; linarith)
  have c147 : CommaSpace (logb 2 (3 / 2)) 147 86 53 31 94 55 :=
    c94.stepBelow (by push_cast; linarith)
  have c200 : CommaSpace (logb 2 (3 / 2)) 200 117 53 31 147 86 :=
    c147.stepBelow (by push_cast; linarith)
  have c253 : CommaSpace (logb 2 (3 / 2)) 253 148 53 31 200 117 :=
    c200.stepBelow (by push_cast; linarith)
  have c306 : CommaSpace (logb 2 (3 / 2)) 306 179 53 31 253 148 :=
    c253.stepBelow (by push_cast; linarith)
  exact c306.stepBelow (by push_cast; linarith)

/-- The 665-note circle: 359 → 665. -/
theorem commaSpace_665 : CommaSpace (logb 2 (3 / 2)) 665 389 359 210 306 179 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  exact commaSpace_359.stepAbove (by push_cast; linarith)

theorem twoStep_12 : TwoStep (logb 2 (3 / 2)) 12 7 7 4 5 3 := commaSpace_12.twoStep_fifth
theorem twoStep_41 : TwoStep (logb 2 (3 / 2)) 41 24 12 7 29 17 := commaSpace_41.twoStep_fifth
theorem twoStep_53 : TwoStep (logb 2 (3 / 2)) 53 31 12 7 41 24 := commaSpace_53.twoStep_fifth
theorem twoStep_359 : TwoStep (logb 2 (3 / 2)) 359 210 53 31 306 179 :=
  commaSpace_359.twoStep_fifth
theorem twoStep_665 : TwoStep (logb 2 (3 / 2)) 665 389 359 210 306 179 :=
  commaSpace_665.twoStep_fifth

/-- **Example: the sorted 53-note circle.** Fifth 12 is the lowest note above the tonic,
at the Pythagorean comma `12 α - 7`. -/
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
