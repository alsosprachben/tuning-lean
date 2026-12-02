import Mathlib
import TuningLean.CollatzCoverage

/-!
# Every cycle stays within one comma of its counted notes

A cycle is a circle of `k` tempered intervals that comes down `m` octaves in all
(`Collatz.lean`, and `CollatzAnyInterval.lean` for any interval `p/q`). Divide the octave
into `k` equal steps. This file shows that every member of a cycle lies less than one comma
from the note that counting puts it on. So a cycle is a temperament of its own equal scale.

**Three notes for each position.** All three are measured in octaves above the first member.

* `counted`: the counted note. Each interval counts `m` steps up and each octave the circle
  has come down counts `k` steps down, so member `i` is counted on step
  `i m - k (lift a i)` (`countedPos`). Nothing is measured.
* `pureNote`: `i` pure intervals up, and down the same octaves.
* `height`: the member the cycle has there.

**The note is the remainder, and the octave is the quotient.**

* `countedPos_emod`: whatever its octaves, the counted position lies on the note
  `i m mod k`, the note that the procedure of *Equal Pythagorean Temperament* gives
  (`Coverage.note`).
* `countedPos_eq_note_iff`, `follows_procedure_iff`: it is that note in the first octave
  exactly when the octaves so far are the quotient `⌊i m / k⌋`. That holds at every position
  exactly for the evenly spaced circle, which `CollatzCoverage.lean` classifies.

**Why the member stays within a comma.** Two facts, both exact.

* `pureNote_sub_counted`: the pure note is `i/k` of the comma from the counted note. The
  `k` pure intervals miss the `m` octaves by the comma (`commaI`), and the equal scale
  spreads that miss evenly.
* `ChainI.height_sub_pureNote`, `ChainI.commaI_eq_sum`: the member is away from its pure
  note by the temperings of the intervals so far, one beat each, and all `k` temperings
  together are exactly the comma. That is what closing means.

Every tempering goes the same way. So:

* `ChainI.counted_bounds`: a member is above its counted note by less than `1 - i/k` of the
  comma, and below it by less than `i/k` of the comma.
* `ChainI.within_comma`: every member is within one comma of its counted note.
* `ChainOverI.counted_bounds`, `ChainOverI.within_comma`: the same for intervals one beat
  narrow, with the bounds exchanged.
* `Chain.within_comma`, `ChainM.within_comma`: these for the 5th, which are the cycles of
  `3n + 1` and of `3n - 1`.

**On its counted note.** A member is *on its counted note* when it is within half a step of
it, and so nearer to it than to any other note of the octave (`OnCounted`,
`onCounted_iff`). This is a comparison of whole numbers.

* `ChainI.onCounted`, `ChainOverI.onCounted`: when the comma is under half a step, every
  member is on its counted note. The condition is that the comma stacked `2k` times is less
  than an octave (`mul_commaI_lt_one_iff`, `neg_mul_commaI_lt_one_iff`).

**The known cycles.**

* `fourths_onCounted`: `1, 4, 2`. Its comma, the 4th, is under half of its octave of one
  note.
* `fifth_onCounted`: `1` of `3n - 1`. Its comma, the 5th, is not under half of its octave
  of one note. Its one member is on its counted note, as a first member always is.
* `tone_onCounted`: `5, 7` of `3n - 1`. Its comma, the whole tone, is under half a step of
  its octave of two notes.
* `apotome_onCounted`: the cycle through 17 of `3n - 1`. Its comma, the apotome, is over
  half a step of its octave of seven notes (`apotome_comma`), so the members are checked one
  by one. Each is on its counted note, although the pure stack is not: by its seventh note
  it is more than half a step away (`apotome_pure_off`). The counted positions are
  `0, 4, 8, 12, 9, 13, 17` (`apotome_countedPos`): the seven notes of the octave, each once,
  over three octaves.

This is the classical cycle equation read one link at a time. It says nothing about whether
other cycles exist.
-/

open Real Finset

namespace TuningLean

namespace Collatz

open HybridMean

/-! ## The three notes of a position -/

/-- **The counted position** of member `i`, in steps of an octave of `k` equal steps. Each
interval counts `m` steps up, where `m = lift a k` is the octaves of the whole circle, and
each octave the circle has come down counts `k` steps down. Nothing is measured. -/
def countedPos (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℤ := (i : ℤ) * lift a k - (k : ℤ) * lift a i

/-- The counted note, in octaves above the first member. -/
noncomputable def counted (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ := (countedPos k a i : ℝ) / k

/-- The pure note, in octaves above the first member: `i` pure intervals `p/q` up, and down
the octaves the circle has come down. -/
noncomputable def pureNote (p q : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  i * logb 2 ((p : ℝ) / q) - lift a i

/-- The member itself, in octaves above the first member. -/
noncomputable def height (x : ℕ → ℕ) (i : ℕ) : ℝ := logb 2 (x i) - logb 2 (x 0)

/-- The comma of the circle, in octaves: its `m` octaves less its `k` pure intervals. It is
positive when the pure intervals fall short of the octaves, and negative when they
overshoot. -/
noncomputable def commaI (p q k : ℕ) (a : ℕ → ℕ) : ℝ :=
  lift a k - k * logb 2 ((p : ℝ) / q)

@[simp] theorem countedPos_zero (k : ℕ) (a : ℕ → ℕ) : countedPos k a 0 = 0 := by
  simp [countedPos]

/-- The circle ends where it began. -/
@[simp] theorem countedPos_self (k : ℕ) (a : ℕ → ℕ) : countedPos k a k = 0 := by
  unfold countedPos
  ring

/-- For the 5th, the comma is the `m - k` octaves less the `k` pure 5ths of `Collatz.lean`. -/
theorem commaI_three_one (k : ℕ) (a : ℕ → ℕ) :
    commaI 3 1 k a = ((lift a k : ℝ) - k) - k * P := by
  have e : P = logb 2 3 - 1 := by
    unfold P
    rw [logb_div (by norm_num) (by norm_num), logb_self_eq_one (by norm_num)]
  unfold commaI
  rw [e]
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
  ring

/-! ## The note is the remainder, and the octave is the quotient -/

/-- **The note is the remainder.** Whatever the octaves, the counted position of member `i`
lies on the note `i m mod k`, the note that the procedure of *Equal Pythagorean Temperament*
gives it. -/
theorem countedPos_emod (k : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    countedPos k a i % (k : ℤ) = (Coverage.note k (lift a k) i : ℤ) := by
  unfold countedPos Coverage.note
  rw [Int.sub_mul_emod_self_left]
  norm_cast

/-- **The octave is the quotient exactly on the procedure.** The counted position of member
`i` is the note `i m mod k` itself, in the first octave, exactly when the octaves the circle
has come down so far are the quotient `⌊i m / k⌋`. -/
theorem countedPos_eq_note_iff {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (i : ℕ) :
    countedPos k a i = (Coverage.note k (lift a k) i : ℤ) ↔ lift a i = i * lift a k / k := by
  have h1 : (k : ℤ) * ((i * lift a k / k : ℕ) : ℤ) + ((i * lift a k % k : ℕ) : ℤ) =
      (i : ℤ) * lift a k := by
    exact_mod_cast Nat.div_add_mod (i * lift a k) k
  unfold countedPos Coverage.note
  constructor
  · intro h
    have h2 : (k : ℤ) * lift a i = k * ((i * lift a k / k : ℕ) : ℤ) := by linarith
    have h3 : (lift a i : ℤ) = ((i * lift a k / k : ℕ) : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast hk.ne') h2
    exact_mod_cast h3
  · intro h
    rw [h]
    linarith

/-- **A circle follows the procedure exactly when it is evenly spaced.** Every counted
position is the note `i m mod k` in the first octave exactly when the links are those of the
evenly spaced circle. -/
theorem follows_procedure_iff {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) :
    (∀ i, i ≤ k → countedPos k a i = (Coverage.note k (lift a k) i : ℤ)) ↔
      ∀ j, j < k → a j = evenLinks k (lift a k) j := by
  simp only [countedPos_eq_note_iff hk]
  constructor
  · intro h j hj
    have h1 := h j (by omega)
    have h2 := h (j + 1) (by omega)
    rw [lift_succ] at h2
    unfold evenLinks
    omega
  · intro h i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := h i (by omega)
      have h3 : i * lift a k / k ≤ (i + 1) * lift a k / k :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
      rw [lift_succ, h1, h2]
      unfold evenLinks
      omega

/-! ## The pure note against the counted note -/

/-- **The pure note is `i/k` of the comma from the counted note.** The `k` pure intervals
miss the `m` octaves by the comma, and the equal scale spreads that miss evenly. -/
theorem pureNote_sub_counted (p q : ℕ) {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (i : ℕ) :
    pureNote p q a i - counted k a i = -((i : ℝ) / k) * commaI p q k a := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold pureNote counted countedPos commaI
  push_cast
  field_simp
  ring

/-- So the pure note is `i/k` of the size of the comma from its counted note. -/
theorem abs_pureNote_sub_counted (p q : ℕ) {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (i : ℕ) :
    |pureNote p q a i - counted k a i| = (i : ℝ) / k * |commaI p q k a| := by
  have h : (0 : ℝ) ≤ (i : ℝ) / k := by positivity
  rw [pureNote_sub_counted p q hk, abs_mul, abs_neg, abs_of_nonneg h]

/-! ## The member against the pure note -/

private theorem linkI_log {p q a x x' : ℕ} (h : 2 ^ a * q * x' = p * x + 1) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) (hx' : 0 < x') :
    logb 2 (x' : ℝ) - logb 2 (x : ℝ) =
      logb 2 ((p : ℝ) / q) - a + logb 2 (1 + 1 / ((p : ℝ) * x)) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hxr' : (0 : ℝ) < x' := by exact_mod_cast hx'
  have hR : (2 : ℝ) ^ a * q * x' = p * x + 1 := by exact_mod_cast h
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have e0 : logb 2 ((2 : ℝ) ^ a * q * x') = a + logb 2 (q : ℝ) + logb 2 (x' : ℝ) := by
    rw [logb_mul (by positivity) hxr'.ne', logb_mul h2a.ne' hqr.ne', logb_pow,
      logb_self_eq_one (by norm_num), mul_one]
  have e1 : (1 : ℝ) + 1 / ((p : ℝ) * x) = ((p : ℝ) * x + 1) / ((p : ℝ) * x) := by
    field_simp
  have e2 : logb 2 (((p : ℝ) * x + 1) / ((p : ℝ) * x)) =
      logb 2 ((p : ℝ) * x + 1) - (logb 2 (p : ℝ) + logb 2 (x : ℝ)) := by
    rw [logb_div (by positivity) (by positivity), logb_mul hpr.ne' hxr.ne']
  have e3 : logb 2 ((p : ℝ) / q) = logb 2 (p : ℝ) - logb 2 (q : ℝ) :=
    logb_div hpr.ne' hqr.ne'
  rw [e1, e2, e3, ← hR, e0]
  ring

private theorem linkOverI_log {p q a x x' : ℕ} (h : 2 ^ a * q * x' + 1 = p * x) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) (hx' : 0 < x') :
    logb 2 (x' : ℝ) - logb 2 (x : ℝ) =
      logb 2 ((p : ℝ) / q) - a + logb 2 (1 - 1 / ((p : ℝ) * x)) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hxr' : (0 : ℝ) < x' := by exact_mod_cast hx'
  have hR : (2 : ℝ) ^ a * q * x' + 1 = p * x := by exact_mod_cast h
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have e0 : logb 2 ((2 : ℝ) ^ a * q * x') = a + logb 2 (q : ℝ) + logb 2 (x' : ℝ) := by
    rw [logb_mul (by positivity) hxr'.ne', logb_mul h2a.ne' hqr.ne', logb_pow,
      logb_self_eq_one (by norm_num), mul_one]
  have e1 : (1 : ℝ) - 1 / ((p : ℝ) * x) = ((2 : ℝ) ^ a * q * x') / ((p : ℝ) * x) := by
    rw [← hR]
    field_simp
    ring
  have e2 : logb 2 (((2 : ℝ) ^ a * q * x') / ((p : ℝ) * x)) =
      logb 2 ((2 : ℝ) ^ a * q * x') - (logb 2 (p : ℝ) + logb 2 (x : ℝ)) := by
    rw [logb_div (by positivity) (by positivity), logb_mul hpr.ne' hxr.ne']
  have e3 : logb 2 ((p : ℝ) / q) = logb 2 (p : ℝ) - logb 2 (q : ℝ) :=
    logb_div hpr.ne' hqr.ne'
  rw [e1, e2, e3, e0]
  ring

/-- The members of a circle that returns to its start are all positive. -/
theorem ChainI.pos {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hk : 0 < k)
    (hc : x k = x 0) : ∀ j, j ≤ k → 0 < x j := by
  have hs : ∀ j, j < k → 0 < x (j + 1) := by
    intro j hj
    have h1 := h j hj
    by_contra h0
    have h0' : x (j + 1) = 0 := by omega
    rw [h0', mul_zero] at h1
    omega
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h1 := hs (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk, hc] at h1
  · have h1 := hs (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj0] at h1

/-- The same for a circle of narrow intervals. -/
theorem ChainOverI.pos {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x) (hk : 0 < k)
    (hc : x k = x 0) : ∀ j, j ≤ k → 0 < x j := by
  have hs : ∀ j, j < k → 0 < x j := by
    intro j hj
    have h1 := h j hj
    by_contra h0
    have h0' : x j = 0 := by omega
    rw [h0', mul_zero] at h1
    omega
  intro j hj
  rcases Nat.lt_or_ge j k with h1 | h1
  · exact hs j h1
  · have e : j = k := by omega
    rw [e, hc]
    exact hs 0 hk

/-- **The member is above its pure note by the temperings so far.** Each interval of the
chain is a pure interval widened by `log₂(1 + 1/(p x))`, its one beat. -/
theorem ChainI.height_sub_pureNote {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hx : ∀ j, j ≤ k → 0 < x j) : ∀ i, i ≤ k →
    height x i - pureNote p q a i = ∑ j ∈ range i, logb 2 (1 + 1 / ((p : ℝ) * x j)) := by
  intro i
  induction i with
  | zero => intro _; simp [height, pureNote]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := linkI_log (h i (by omega)) hp hq (hx i (by omega)) (hx (i + 1) hi)
    rw [sum_range_succ, ← h1]
    unfold height pureNote
    rw [lift_succ]
    push_cast
    linear_combination h2

/-- **The member is below its pure note by the temperings so far**, when each interval is
one beat narrow. -/
theorem ChainOverI.height_sub_pureNote {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hx : ∀ j, j ≤ k → 0 < x j) : ∀ i, i ≤ k →
    height x i - pureNote p q a i = ∑ j ∈ range i, logb 2 (1 - 1 / ((p : ℝ) * x j)) := by
  intro i
  induction i with
  | zero => intro _; simp [height, pureNote]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := linkOverI_log (h i (by omega)) hp hq (hx i (by omega)) (hx (i + 1) hi)
    rw [sum_range_succ, ← h1]
    unfold height pureNote
    rw [lift_succ]
    push_cast
    linear_combination h2

/-- **All the temperings together are exactly the comma.** That is what closing means. -/
theorem ChainI.commaI_eq_sum {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) :
    commaI p q k a = ∑ j ∈ range k, logb 2 (1 + 1 / ((p : ℝ) * x j)) := by
  rw [← h.height_sub_pureNote hp hq (h.pos hk hc) k le_rfl]
  unfold height pureNote commaI
  rw [hc]
  ring

/-- The same for narrow intervals: the narrowings together are the comma, which is then
negative. -/
theorem ChainOverI.commaI_eq_sum {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) :
    commaI p q k a = ∑ j ∈ range k, logb 2 (1 - 1 / ((p : ℝ) * x j)) := by
  rw [← h.height_sub_pureNote hp hq (h.pos hk hc) k le_rfl]
  unfold height pureNote commaI
  rw [hc]
  ring

private theorem widening_pos {p x : ℕ} (hp : 0 < p) (hx : 0 < x) :
    0 < logb 2 (1 + 1 / ((p : ℝ) * x)) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : (0 : ℝ) < 1 / ((p : ℝ) * x) := by positivity
  exact logb_pos (by norm_num) (by linarith)

private theorem narrowing_neg {p q a x x' : ℕ} (h : 2 ^ a * q * x' + 1 = p * x) (hq : 0 < q)
    (hx' : 0 < x') : logb 2 (1 - 1 / ((p : ℝ) * x)) < 0 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hxr' : (0 : ℝ) < x' := by exact_mod_cast hx'
  have hR : (2 : ℝ) ^ a * q * x' + 1 = p * x := by exact_mod_cast h
  have h1 : (0 : ℝ) < 2 ^ a * q * x' := by positivity
  have h2 : (1 : ℝ) < (p : ℝ) * x := by linarith
  have h3 : (0 : ℝ) < 1 / ((p : ℝ) * x) := by positivity
  have h4 : 1 / ((p : ℝ) * x) < 1 := by
    rw [div_lt_one (by linarith)]
    exact h2
  exact logb_neg (by norm_num) (by linarith) (by linarith)

/-! ## Within one comma -/

/-- The comma of a circle of wide intervals that closes is positive: the pure intervals
fall short of the octaves. -/
theorem ChainI.commaI_pos {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) : 0 < commaI p q k a := by
  rw [h.commaI_eq_sum hp hq hk hc]
  exact sum_pos (fun j hj => widening_pos hp (h.pos hk hc j (mem_range.mp hj).le))
    (nonempty_range_iff.mpr (by omega))

/-- The comma of a circle of narrow intervals that closes is negative: the pure intervals
overshoot the octaves. -/
theorem ChainOverI.commaI_neg {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) : commaI p q k a < 0 := by
  rw [h.commaI_eq_sum hp hq hk hc]
  have hlt : ∑ j ∈ range k, logb 2 (1 - 1 / ((p : ℝ) * x j)) < ∑ _j ∈ range k, (0 : ℝ) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj =>
      narrowing_neg (h j (mem_range.mp hj)) hq (h.pos hk hc (j + 1) (mem_range.mp hj))
  simpa using hlt

/-- **After the first, every member is above its pure note.** -/
theorem ChainI.pureNote_lt_height {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) {i : ℕ} (hi0 : 0 < i)
    (hi : i ≤ k) : pureNote p q a i < height x i := by
  have hx := h.pos hk hc
  have e := h.height_sub_pureNote hp hq hx i hi
  have hpos : 0 < ∑ j ∈ range i, logb 2 (1 + 1 / ((p : ℝ) * x j)) :=
    sum_pos (fun j hj => widening_pos hp (hx j (by have := mem_range.mp hj; omega)))
      (nonempty_range_iff.mpr (by omega))
  linarith

/-- **Before the close, every member is below its pure note raised by the comma.** -/
theorem ChainI.height_lt_pureNote_add {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hc : x k = x 0) {i : ℕ} (hi : i < k) :
    height x i < pureNote p q a i + commaI p q k a := by
  have hk : 0 < k := by omega
  have hx := h.pos hk hc
  have e := h.height_sub_pureNote hp hq hx i hi.le
  have e2 := h.commaI_eq_sum hp hq hk hc
  have hsplit := sum_range_add_sum_Ico (fun j => logb 2 (1 + 1 / ((p : ℝ) * x j))) hi.le
  have hpos : 0 < ∑ j ∈ Ico i k, logb 2 (1 + 1 / ((p : ℝ) * x j)) :=
    sum_pos (fun j hj => widening_pos hp (hx j (mem_Ico.mp hj).2.le))
      (nonempty_Ico.mpr hi)
  linarith

/-- **After the first, every member is below its pure note**, when each interval is one
beat narrow. -/
theorem ChainOverI.height_lt_pureNote {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) {i : ℕ} (hi0 : 0 < i)
    (hi : i ≤ k) : height x i < pureNote p q a i := by
  have hx := h.pos hk hc
  have e := h.height_sub_pureNote hp hq hx i hi
  have hlt : ∑ j ∈ range i, logb 2 (1 - 1 / ((p : ℝ) * x j)) < ∑ _j ∈ range i, (0 : ℝ) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj =>
      narrowing_neg (h j (by have := mem_range.mp hj; omega)) hq
        (hx (j + 1) (by have := mem_range.mp hj; omega))
  rw [sum_const_zero] at hlt
  linarith

/-- **Before the close, every member is above its pure note lowered by the comma**, when
each interval is one beat narrow. The comma is then negative. -/
theorem ChainOverI.pureNote_add_lt_height {p q k : ℕ} {a x : ℕ → ℕ}
    (h : ChainOverI p q k a x) (hp : 0 < p) (hq : 0 < q) (hc : x k = x 0) {i : ℕ}
    (hi : i < k) : pureNote p q a i + commaI p q k a < height x i := by
  have hk : 0 < k := by omega
  have hx := h.pos hk hc
  have e := h.height_sub_pureNote hp hq hx i hi.le
  have e2 := h.commaI_eq_sum hp hq hk hc
  have hsplit := sum_range_add_sum_Ico (fun j => logb 2 (1 - 1 / ((p : ℝ) * x j))) hi.le
  have hlt : ∑ j ∈ Ico i k, logb 2 (1 - 1 / ((p : ℝ) * x j)) < ∑ _j ∈ Ico i k, (0 : ℝ) :=
    sum_lt_sum_of_nonempty (nonempty_Ico.mpr hi) fun j hj =>
      narrowing_neg (h j (mem_Ico.mp hj).2) hq (hx (j + 1) (mem_Ico.mp hj).2)
  rw [sum_const_zero] at hlt
  linarith

/-- **How far a member is from its counted note.** After the first and before the close, a
member is above its counted note by less than `1 - i/k` of the comma, and below it by less
than `i/k` of the comma. -/
theorem ChainI.counted_bounds {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hp : 0 < p)
    (hq : 0 < q) (hc : x k = x 0) {i : ℕ} (hi0 : 0 < i) (hi : i < k) :
    -((i : ℝ) / k) * commaI p q k a < height x i - counted k a i ∧
      height x i - counted k a i < (1 - (i : ℝ) / k) * commaI p q k a := by
  have hk : 0 < k := by omega
  have h1 := h.pureNote_lt_height hp hq hk hc hi0 hi.le
  have h2 := h.height_lt_pureNote_add hp hq hc hi
  have h3 := pureNote_sub_counted p q hk a i
  constructor <;> linarith

/-- The same when each interval is one beat narrow. The comma is negative, so the bounds
are exchanged: a member is below its counted note by less than `1 - i/k` of the comma, and
above it by less than `i/k` of the comma. -/
theorem ChainOverI.counted_bounds {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hc : x k = x 0) {i : ℕ} (hi0 : 0 < i) (hi : i < k) :
    (1 - (i : ℝ) / k) * commaI p q k a < height x i - counted k a i ∧
      height x i - counted k a i < -((i : ℝ) / k) * commaI p q k a := by
  have hk : 0 < k := by omega
  have h1 := h.height_lt_pureNote hp hq hk hc hi0 hi.le
  have h2 := h.pureNote_add_lt_height hp hq hc hi
  have h3 := pureNote_sub_counted p q hk a i
  constructor <;> linarith

private theorem height_zero (x : ℕ → ℕ) : height x 0 = 0 := by simp [height]

private theorem counted_zero (k : ℕ) (a : ℕ → ℕ) : counted k a 0 = 0 := by simp [counted]

private theorem counted_self (k : ℕ) (a : ℕ → ℕ) : counted k a k = 0 := by simp [counted]

private theorem height_self {k : ℕ} {x : ℕ → ℕ} (hc : x k = x 0) : height x k = 0 := by
  simp [height, hc]

/-- **Every cycle stays within one comma of its counted notes.** Each member of a circle of
wide intervals that closes is less than one comma from the note that counting puts it on. -/
theorem ChainI.within_comma {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) {i : ℕ} (hi : i ≤ k) :
    |height x i - counted k a i| < commaI p q k a := by
  have hC := h.commaI_pos hp hq hk hc
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [height_zero, counted_zero, sub_zero, abs_zero]
    exact hC
  rcases Nat.lt_or_ge i k with hik | hik
  · obtain ⟨h1, h2⟩ := h.counted_bounds hp hq hc hi0 hik
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hr0 : (0 : ℝ) < (i : ℝ) / k := div_pos (by exact_mod_cast hi0) hkr
    have hr1 : (i : ℝ) / k < 1 := by
      rw [div_lt_one hkr]
      exact_mod_cast hik
    have m1 := mul_pos hr0 hC
    have m2 := mul_pos (sub_pos.mpr hr1) hC
    rw [abs_lt]
    constructor <;> linarith
  · have e : i = k := by omega
    rw [e, height_self hc, counted_self, sub_zero, abs_zero]
    exact hC

/-- **The same when each interval is one beat narrow.** The size of the comma is then the
overshoot of the pure intervals. -/
theorem ChainOverI.within_comma {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0) {i : ℕ} (hi : i ≤ k) :
    |height x i - counted k a i| < -commaI p q k a := by
  have hC := h.commaI_neg hp hq hk hc
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [height_zero, counted_zero, sub_zero, abs_zero]
    linarith
  rcases Nat.lt_or_ge i k with hik | hik
  · obtain ⟨h1, h2⟩ := h.counted_bounds hp hq hc hi0 hik
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hr0 : (0 : ℝ) < (i : ℝ) / k := div_pos (by exact_mod_cast hi0) hkr
    have hr1 : (i : ℝ) / k < 1 := by
      rw [div_lt_one hkr]
      exact_mod_cast hik
    have m1 := mul_pos hr0 (neg_pos.mpr hC)
    have m2 := mul_pos (sub_pos.mpr hr1) (neg_pos.mpr hC)
    rw [abs_lt]
    constructor <;> linarith
  · have e : i = k := by omega
    rw [e, height_self hc, counted_self, sub_zero, abs_zero]
    linarith

/-! ## The 5th: the cycles of `3n + 1` and of `3n - 1` -/

theorem chainI_three_one {k : ℕ} {a x : ℕ → ℕ} : ChainI 3 1 k a x ↔ Chain k a x := by
  unfold ChainI Chain
  simp only [mul_one]

theorem chainOverI_three_one {k : ℕ} {a x : ℕ → ℕ} : ChainOverI 3 1 k a x ↔ ChainM k a x := by
  unfold ChainOverI ChainM
  simp only [mul_one]

/-- **Every Collatz cycle stays within one comma of its counted notes.** -/
theorem Chain.within_comma {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : 0 < k)
    (hc : x k = x 0) {i : ℕ} (hi : i ≤ k) :
    |height x i - counted k a i| < commaI 3 1 k a :=
  (chainI_three_one.mpr h).within_comma (by norm_num) (by norm_num) hk hc hi

/-- **Every cycle of `3n - 1` stays within one comma of its counted notes.** -/
theorem ChainM.within_comma {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : 0 < k)
    (hc : x k = x 0) {i : ℕ} (hi : i ≤ k) :
    |height x i - counted k a i| < -commaI 3 1 k a :=
  (chainOverI_three_one.mpr h).within_comma (by norm_num) (by norm_num) hk hc hi

/-! ## On its counted note -/

/-- Member `i` is **on its counted note**: it is within half a step of it, and so nearer to
it than to any other note of the octave of `k` equal steps. Written in whole numbers, the
member's `2k`th power is within a factor of 2 of that of the counted note
(`onCounted_iff`). -/
def OnCounted (k : ℕ) (a x : ℕ → ℕ) (i : ℕ) : Prop :=
  x 0 ^ (2 * k) * 2 ^ (2 * (i * lift a k)) < 2 * (x i ^ (2 * k) * 2 ^ (2 * (k * lift a i))) ∧
    x i ^ (2 * k) * 2 ^ (2 * (k * lift a i)) < 2 * (x 0 ^ (2 * k) * 2 ^ (2 * (i * lift a k)))

instance (k : ℕ) (a x : ℕ → ℕ) (i : ℕ) : Decidable (OnCounted k a x i) := by
  unfold OnCounted
  infer_instance

private theorem lt_two_mul_iff_logb {y z : ℕ} (hy : 0 < y) (hz : 0 < z) (e f g : ℕ) :
    z ^ e * 2 ^ g < 2 * (y ^ e * 2 ^ f) ↔
      (e : ℝ) * logb 2 (z : ℝ) + g < 1 + ((e : ℝ) * logb 2 (y : ℝ) + f) := by
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have eL : logb 2 ((z : ℝ) ^ e * 2 ^ g) = (e : ℝ) * logb 2 (z : ℝ) + g := by
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
      logb_self_eq_one (by norm_num), mul_one]
  have eR : logb 2 (2 * ((y : ℝ) ^ e * 2 ^ f)) = 1 + ((e : ℝ) * logb 2 (y : ℝ) + f) := by
    rw [logb_mul (by norm_num) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one]
  have key := logb_lt_logb_iff (b := 2) (x := (z : ℝ) ^ e * 2 ^ g)
    (y := 2 * ((y : ℝ) ^ e * 2 ^ f)) (by norm_num) (by positivity) (by positivity)
  rw [← eL, ← eR, key]
  exact_mod_cast Iff.rfl

/-- **The whole-number test is the half step.** A member is on its counted note exactly
when it is less than half a step of the octave of `k` equal steps from it. -/
theorem onCounted_iff {k : ℕ} (hk : 0 < k) {a x : ℕ → ℕ} {i : ℕ} (h0 : 0 < x 0)
    (hi : 0 < x i) : OnCounted k a x i ↔ |height x i - counted k a i| < 1 / (2 * k) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hkr.ne'
  have h2k : (0 : ℝ) < 2 * k := by positivity
  have e : 2 * (k : ℝ) * (height x i - counted k a i) =
      (2 * (k : ℝ) * logb 2 (x i) + 2 * ((k : ℝ) * lift a i)) -
        (2 * (k : ℝ) * logb 2 (x 0) + 2 * ((i : ℝ) * lift a k)) := by
    unfold height counted countedPos
    push_cast
    field_simp
    ring
  unfold OnCounted
  rw [lt_two_mul_iff_logb hi h0, lt_two_mul_iff_logb h0 hi, abs_lt, ← neg_div,
    div_lt_iff₀ h2k, lt_div_iff₀ h2k]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The first member is always on its counted note. -/
theorem onCounted_zero (k : ℕ) (a : ℕ → ℕ) {x : ℕ → ℕ} (h0 : 0 < x 0) : OnCounted k a x 0 := by
  have h1 : 0 < x 0 ^ (2 * k) := pow_pos h0 _
  unfold OnCounted
  simp only [zero_mul, mul_zero, pow_zero, mul_one, lift_zero]
  omega

/-! ## The comma against half a step, in whole numbers -/

/-- **The comma stacked `n` times is less than an octave**, as a comparison of whole
numbers, for a comma whose pure intervals fall short. -/
theorem mul_commaI_lt_one_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) (a : ℕ → ℕ)
    (n : ℕ) :
    (n : ℝ) * commaI p q k a < 1 ↔ (2 ^ lift a k * q ^ k) ^ n < 2 * (p ^ k) ^ n := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have eA : logb 2 (((2 : ℝ) ^ lift a k * (q : ℝ) ^ k) ^ n) =
      (n : ℝ) * ((lift a k : ℝ) + k * logb 2 (q : ℝ)) := by
    rw [logb_pow, logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
      logb_self_eq_one (by norm_num), mul_one]
  have eB : logb 2 (2 * ((p : ℝ) ^ k) ^ n) = 1 + (n : ℝ) * ((k : ℝ) * logb 2 (p : ℝ)) := by
    rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num), logb_pow,
      logb_pow]
  have eC : commaI p q k a = (lift a k : ℝ) - k * (logb 2 (p : ℝ) - logb 2 (q : ℝ)) := by
    unfold commaI
    rw [logb_div hpr.ne' hqr.ne']
  have key := logb_lt_logb_iff (b := 2) (x := ((2 : ℝ) ^ lift a k * (q : ℝ) ^ k) ^ n)
    (y := 2 * ((p : ℝ) ^ k) ^ n) (by norm_num) (by positivity) (by positivity)
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [← key, eA, eB, eC]
  constructor <;> intro h <;> linarith

/-- The same for a comma whose pure intervals overshoot. -/
theorem neg_mul_commaI_lt_one_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) (a : ℕ → ℕ)
    (n : ℕ) :
    -((n : ℝ) * commaI p q k a) < 1 ↔ (p ^ k) ^ n < 2 * (2 ^ lift a k * q ^ k) ^ n := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have eA : logb 2 (2 * ((2 : ℝ) ^ lift a k * (q : ℝ) ^ k) ^ n) =
      1 + (n : ℝ) * ((lift a k : ℝ) + k * logb 2 (q : ℝ)) := by
    rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num), logb_pow,
      logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
      logb_self_eq_one (by norm_num), mul_one]
  have eB : logb 2 (((p : ℝ) ^ k) ^ n) = (n : ℝ) * ((k : ℝ) * logb 2 (p : ℝ)) := by
    rw [logb_pow, logb_pow]
  have eC : commaI p q k a = (lift a k : ℝ) - k * (logb 2 (p : ℝ) - logb 2 (q : ℝ)) := by
    unfold commaI
    rw [logb_div hpr.ne' hqr.ne']
  have key := logb_lt_logb_iff (b := 2) (x := ((p : ℝ) ^ k) ^ n)
    (y := 2 * ((2 : ℝ) ^ lift a k * (q : ℝ) ^ k) ^ n) (by norm_num) (by positivity)
    (by positivity)
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [← key, eA, eB, eC]
  constructor <;> intro h <;> linarith

/-- **A comma under half a step keeps every member on its counted note.** If the comma of a
circle of wide intervals, stacked `2k` times, is less than an octave, every member of a
cycle on that circle is on its counted note. Nothing more needs checking. -/
theorem ChainI.onCounted {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0)
    (hC : (2 ^ lift a k * q ^ k) ^ (2 * k) < 2 * (p ^ k) ^ (2 * k)) {i : ℕ} (hi : i ≤ k) :
    OnCounted k a x i := by
  have hx := h.pos hk hc
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := h.within_comma hp hq hk hc hi
  have h2 := (mul_commaI_lt_one_iff hp hq k a (2 * k)).mpr hC
  push_cast at h2
  rw [onCounted_iff hk (hx 0 (by omega)) (hx i hi)]
  refine lt_trans h1 ?_
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- The same when each interval is one beat narrow. -/
theorem ChainOverI.onCounted {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hc : x k = x 0)
    (hC : (p ^ k) ^ (2 * k) < 2 * (2 ^ lift a k * q ^ k) ^ (2 * k)) {i : ℕ} (hi : i ≤ k) :
    OnCounted k a x i := by
  have hx := h.pos hk hc
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := h.within_comma hp hq hk hc hi
  have h2 := (neg_mul_commaI_lt_one_iff hp hq k a (2 * k)).mpr hC
  push_cast at h2
  rw [onCounted_iff hk (hx 0 (by omega)) (hx i hi)]
  refine lt_trans h1 ?_
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-! ## The known cycles -/

/-- **`1, 4, 2`.** The circle of one 4th. Its comma, the 4th itself, is under half of its
octave of one note, and its one member is on its counted note. -/
theorem fourths_onCounted : ∀ i, i ≤ 1 → OnCounted 1 (fun _ => 2) (fun _ => 1) i := by
  have h : Chain 1 (fun _ => 2) (fun _ => 1) := by
    unfold Chain
    decide
  intro i hi
  exact (chainI_three_one.mpr h).onCounted (by norm_num) (by norm_num) (by norm_num) rfl
    (by decide) hi

/-- **`1` of `3n - 1`.** The circle of one 5th. Its comma, the 5th itself, is not under
half of its octave of one note, so `ChainOverI.onCounted` does not apply. Its one member is
on its counted note all the same, as a first member always is (`onCounted_zero`). -/
theorem fifth_onCounted :
    (1 : ℝ) / (2 * 1) ≤ -commaI 3 1 1 (fun _ => 1) ∧ OnCounted 1 (fun _ => 1) (fun _ => 1) 0 := by
  have h : ¬ (-(((2 : ℕ) : ℝ) * commaI 3 1 1 (fun _ => 1)) < 1) := by
    rw [neg_mul_commaI_lt_one_iff (by norm_num) (by norm_num)]
    decide
  push_cast at h
  refine ⟨?_, onCounted_zero 1 _ (by norm_num)⟩
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The members of the cycle `5, 7` of `3n - 1`. -/
def toneMembers (i : ℕ) : ℕ := if i = 1 then 7 else 5

/-- The links of the cycle `5, 7` of `3n - 1`: a 5th down, and a 4th up. -/
def toneLinks (i : ℕ) : ℕ := if i = 1 then 2 else 1

theorem tone_chain : ChainM 2 toneLinks toneMembers := by
  unfold ChainM
  decide

/-- **`5, 7` of `3n - 1`.** The circle of two whole tones. Its comma, the whole tone, is
under half a step of its octave of two notes, so both members are on their counted notes
with nothing more to check. -/
theorem tone_onCounted : ∀ i, i ≤ 2 → OnCounted 2 toneLinks toneMembers i := fun _ hi =>
  (chainOverI_three_one.mpr tone_chain).onCounted (by norm_num) (by norm_num) (by norm_num)
    rfl (by decide) hi

/-- The members of the cycle through 17 of `3n - 1`. -/
def apotomeMembers (i : ℕ) : ℕ := [17, 25, 37, 55, 41, 61, 91, 17].getD i 0

theorem apotome_chain : ChainM 7 apotomeLinks apotomeMembers := by
  unfold ChainM
  decide

/-- The counted positions of the cycle through 17: the seven notes of the octave, each
once, over three octaves. The evenly spaced circle would put them on
`0, 4, 1, 5, 2, 6, 3`. -/
theorem apotome_countedPos :
    (List.range 7).map (countedPos 7 apotomeLinks) = [0, 4, 8, 12, 9, 13, 17] := by
  decide

/-- **The comma of the cycle through 17 is over half a step.** The apotome, stacked 11
times, is already more than an octave, and half a step is a 14th of one. So this cycle is
not covered by `ChainOverI.onCounted`. -/
theorem apotome_comma : (1 : ℝ) / (2 * 7) < -commaI 3 1 7 apotomeLinks := by
  have h : ¬ (-(((11 : ℕ) : ℝ) * commaI 3 1 7 apotomeLinks) < 1) := by
    rw [neg_mul_commaI_lt_one_iff (by norm_num) (by norm_num)]
    decide
  push_cast at h
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- **The pure stack leaves its counted notes.** By its seventh note, the pure stack of the
cycle through 17 is more than half a step from the note it is counted on. -/
theorem apotome_pure_off :
    (1 : ℝ) / (2 * 7) < |pureNote 3 1 apotomeLinks 6 - counted 7 apotomeLinks 6| := by
  have h : ¬ (-(((11 : ℕ) : ℝ) * commaI 3 1 7 apotomeLinks) < 1) := by
    rw [neg_mul_commaI_lt_one_iff (by norm_num) (by norm_num)]
    decide
  have hC : commaI 3 1 7 apotomeLinks < 0 :=
    (chainOverI_three_one.mpr apotome_chain).commaI_neg (by norm_num) (by norm_num)
      (by norm_num) rfl
  rw [abs_pureNote_sub_counted 3 1 (by norm_num), abs_of_neg hC, div_lt_iff₀ (by norm_num)]
  push_cast at h ⊢
  linarith

/-- **The members stay on them.** Each member of the cycle through 17 is on its counted
note, checked one by one. -/
theorem apotome_onCounted : ∀ i, i < 7 → OnCounted 7 apotomeLinks apotomeMembers i := by
  decide

end Collatz

end TuningLean
