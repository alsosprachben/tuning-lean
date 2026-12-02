import Mathlib
import TuningLean.CollatzEven

/-!
# The evenly spaced circle closes only for the 4th, the 5th and the whole tone

`CollatzEven.lean` shows that the evenly spaced circle, the circle of `k` 5ths tuned inside
one octave, bounds every cycle. This file settles whether that circle is itself a cycle. It
is the one family of circles for which the divisibility question can be answered for every
size, with no checking of starts.

**The mechanism.** When `k` and `m` have no common factor, the evenly spaced circle can be
started at another of its links so that it is the same circle with a single note raised an
octave (`exists_rot_evenLinks`). The two starts are the same cycle, so if one sum of notes
is a multiple of the beat number then so is the other, and then so is their difference,
which is one note: a power of 3 times a power of 2. A beat number has no factor 2 or 3. So
it is 1.

**Powers of 2 and 3 that differ by one.** `two_pow_eq_three_pow_succ`,
`three_pow_eq_two_pow_succ` and `gersonides`: the only numbers of the form `2^a 3^b`
that differ by one are 1 and 2, 2 and 3, 3 and 4, 8 and 9. This is the theorem of Gersonides
(Levi ben Gerson, 1343), written for the music theorist Philippe de Vitry. As intervals
they are the octave, the 5th, the 4th and the whole tone.

**The result.**

* `evenLinks_closes`, `evenLinks_closes_iff`: an evenly spaced circle closes only when it
  is the circle of 4ths, on 1. So the circle conjecture holds for every evenly spaced
  circle (`circleConjecture_even`).
* `evenLinks_closesOver`, `evenLinks_closesOver_iff`: an evenly spaced circle closes over
  only when it is the circle of 5ths, on 1, or the circle of whole tones (a 5th down and a
  4th up, repeated), on 5. So the mirror conjecture holds for every evenly spaced circle
  (`mirrorConjecture_even`).

The comma tempered out is `4/3`, `3/2` or `9/8` to the power of the number of times round:
the three of Gersonides' pairs that have a power of 3 in them.

**The two-step rule.** `noteSum_add` and `beat_add`: when two circles are joined, the sum of
the notes and the beat number of the whole follow the same rule from the parts, `3^d` times
the first plus `2^(lift)` times the second. `Closes.of_period` and `ClosesOver.of_period`
use it to pass from a circle gone round several times to the circle gone round once.

For `3n + 1`, that the evenly spaced circle is not a cycle appears to be the theorem of
K. Knight, "Collatz high cycles do not exist", Discrete Mathematics 349 (2026). We know
that paper only from its abstract and from citations of it, and have not compared the
proofs.
-/

open Finset

namespace TuningLean

namespace Collatz

/-! ## Powers of 2 and 3 that differ by one -/

private theorem three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private theorem three_pow_mod_eighty (k : ℕ) :
    3 ^ k % 80 = 1 ∨ 3 ^ k % 80 = 3 ∨ 3 ^ k % 80 = 9 ∨ 3 ^ k % 80 = 27 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private theorem two_pow_mod_five (m : ℕ) : 2 ^ m % 5 ≠ 0 := by
  have h : 2 ^ m % 5 = 1 ∨ 2 ^ m % 5 = 2 ∨ 2 ^ m % 5 = 4 ∨ 2 ^ m % 5 = 3 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  omega

private theorem three_pow_injective : Function.Injective (fun n : ℕ => 3 ^ n) :=
  Nat.pow_right_injective (by norm_num)

/-- **A power of 2 is one more than a power of 3** only for `2 = 1 + 1` and `4 = 3 + 1`. -/
theorem two_pow_eq_three_pow_succ {m k : ℕ} (h : 2 ^ m = 3 ^ k + 1) :
    (m = 1 ∧ k = 0) ∨ (m = 2 ∧ k = 1) := by
  have hm : m < 3 := by
    by_contra hcon
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hcon)
    have h8 : 2 ^ (3 + e) % 8 = 0 := by
      rw [pow_add]
      norm_num
    have := three_pow_mod_eight k
    omega
  interval_cases m
  · rw [pow_zero] at h
    have : 0 < 3 ^ k := by positivity
    omega
  · rw [pow_one] at h
    exact Or.inl ⟨rfl, three_pow_injective (show 3 ^ k = 3 ^ 0 by rw [pow_zero]; omega)⟩
  · have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h
    exact Or.inr ⟨rfl, three_pow_injective (show 3 ^ k = 3 ^ 1 by rw [pow_one]; omega)⟩

/-- **A power of 3 is one more than a power of 2** only for `3 = 2 + 1` and `9 = 8 + 1`. -/
theorem three_pow_eq_two_pow_succ {m k : ℕ} (h : 3 ^ k = 2 ^ m + 1) :
    (k = 1 ∧ m = 1) ∨ (k = 2 ∧ m = 3) := by
  have hm : m < 4 := by
    by_contra hcon
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hcon)
    have h16 : 2 ^ (4 + e) % 16 = 0 := by
      rw [pow_add]
      norm_num
    have h80 := three_pow_mod_eighty k
    have h5 := two_pow_mod_five (4 + e)
    omega
  have h80 := three_pow_mod_eighty k
  interval_cases m
  · rw [pow_zero] at h
    omega
  · rw [pow_one] at h
    exact Or.inl ⟨three_pow_injective (show 3 ^ k = 3 ^ 1 by rw [pow_one]; omega), rfl⟩
  · have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h
    omega
  · have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [h8] at h
    exact Or.inr ⟨three_pow_injective (show 3 ^ k = 3 ^ 2 by rw [h9]; omega), rfl⟩

/-- A power of 2 is not a positive power of 3. -/
theorem two_pow_ne_three_pow (x : ℕ) {y : ℕ} (hy : 0 < y) : 2 ^ x ≠ 3 ^ y := by
  intro h
  have h3 : 3 ∣ 2 ^ x := h ▸ dvd_pow_self 3 hy.ne'
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

/-- **Gersonides (1343).** Two numbers of the form `2^a 3^b` differ by one only for 1 and
2, 2 and 3, 3 and 4, 8 and 9: as intervals, the octave, the 5th, the 4th and the whole
tone. -/
theorem gersonides {a b c d : ℕ} (h : 2 ^ a * 3 ^ b + 1 = 2 ^ c * 3 ^ d) :
    2 ^ a * 3 ^ b = 1 ∨ 2 ^ a * 3 ^ b = 2 ∨ 2 ^ a * 3 ^ b = 3 ∨ 2 ^ a * 3 ^ b = 8 := by
  have hac : a = 0 ∨ c = 0 := by
    by_contra hcon
    have ha : a ≠ 0 := fun e => hcon (Or.inl e)
    have hc : c ≠ 0 := fun e => hcon (Or.inr e)
    have h1 : 2 ∣ 2 ^ a * 3 ^ b := Dvd.dvd.mul_right (dvd_pow_self 2 ha) _
    have h2 : 2 ∣ 2 ^ c * 3 ^ d := Dvd.dvd.mul_right (dvd_pow_self 2 hc) _
    omega
  have hbd : b = 0 ∨ d = 0 := by
    by_contra hcon
    have hb : b ≠ 0 := fun e => hcon (Or.inl e)
    have hd : d ≠ 0 := fun e => hcon (Or.inr e)
    have h1 : 3 ∣ 2 ^ a * 3 ^ b := Dvd.dvd.mul_left (dvd_pow_self 3 hb) _
    have h2 : 3 ∣ 2 ^ c * 3 ^ d := Dvd.dvd.mul_left (dvd_pow_self 3 hd) _
    omega
  rcases hac with rfl | rfl <;> rcases hbd with rfl | rfl
  · simp
  · simp only [pow_zero, one_mul, mul_one] at h ⊢
    rcases two_pow_eq_three_pow_succ h.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  · simp only [pow_zero, one_mul, mul_one] at h ⊢
    rcases three_pow_eq_two_pow_succ h.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  · simp only [pow_zero, mul_one] at h
    have : 0 < 2 ^ a * 3 ^ b := by positivity
    omega

/-! ## Two circles joined -/

theorem noteSum_pos (a : ℕ → ℕ) {k : ℕ} (hk : 0 < k) : 0 < noteSum a k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [noteSum_succ]
  positivity

/-- **The notes of two circles joined.** A circle of `j` links followed by a circle of `d`
links: the first circle's notes are tripled `d` times, and the second circle's notes are
raised by the octaves of the first. -/
theorem noteSum_add (a : ℕ → ℕ) (j d : ℕ) :
    noteSum a (j + d) =
      3 ^ d * noteSum a j + 2 ^ lift a j * noteSum (fun i => a (j + i)) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, noteSum_succ, ih, noteSum_succ, lift_shift]
    ring

/-- **The beat numbers of two circles joined follow the same rule as their notes.** -/
theorem beat_add (a : ℕ → ℕ) (j d : ℕ) :
    beat (j + d) a = 3 ^ d * beat j a + 2 ^ lift a j * beat d (fun i => a (j + i)) := by
  unfold beat
  rw [lift_shift]
  ring

/-! ## A circle gone round several times -/

private theorem period_mul {k : ℕ} {a : ℕ → ℕ} (hp : ∀ i, a (k + i) = a i) :
    ∀ d i, a (d * k + i) = a i := by
  intro d
  induction d with
  | zero => intro i; simp
  | succ d ih =>
    intro i
    rw [show (d + 1) * k + i = k + (d * k + i) by ring, hp, ih]

/-- Round `d` times, the links total `d` times as much. -/
theorem lift_period {k : ℕ} {a : ℕ → ℕ} (hp : ∀ i, a (k + i) = a i) (d : ℕ) :
    lift a (d * k) = d * lift a k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show (d + 1) * k = d * k + k by ring, lift_shift, ih, funext (period_mul hp d)]
    ring

/-- Round `d` times, the sum of the notes and the beat number grow in the same proportion:
`S_d (2^m - 3^k) = S_1 (2^(d m) - 3^(d k))`. -/
theorem noteSum_period {k : ℕ} {a : ℕ → ℕ} (hp : ∀ i, a (k + i) = a i) (d : ℕ) :
    (noteSum a (d * k) : ℤ) * (2 ^ lift a k - 3 ^ k) =
      noteSum a k * ((2 ^ lift a k) ^ d - (3 ^ k) ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : noteSum a ((d + 1) * k) =
        3 ^ k * noteSum a (d * k) + (2 ^ lift a k) ^ d * noteSum a k := by
      rw [show (d + 1) * k = d * k + k by ring, noteSum_add, lift_period hp,
        funext (period_mul hp d), pow_mul']
    rw [e]
    push_cast
    linear_combination (3 : ℤ) ^ k * ih

private theorem pow_period_ne {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (L : ℕ) :
    ((2 : ℤ) ^ L) ^ d - (3 ^ k) ^ d ≠ 0 := by
  have h := two_pow_ne_three_pow (L * d) (Nat.mul_pos hk hd)
  rw [← pow_mul, ← pow_mul]
  intro h0
  apply h
  have h1 : (2 : ℤ) ^ (L * d) = 3 ^ (k * d) := by linear_combination h0
  exact_mod_cast h1

/-- **A circle that closes when gone round several times closes when gone round once.** -/
theorem Closes.of_period {k d : ℕ} {a : ℕ → ℕ} {n : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hp : ∀ i, a (k + i) = a i) (h : Closes (d * k) a n) : Closes k a n := by
  unfold Closes at h ⊢
  rw [lift_period hp] at h
  have hZ : ((2 : ℤ) ^ lift a k) ^ d * n = (3 ^ k) ^ d * n + noteSum a (d * k) := by
    rw [← pow_mul, ← pow_mul, mul_comm (lift a k) d, mul_comm k d]
    exact_mod_cast h
  have hid := noteSum_period hp d
  have key : (((2 : ℤ) ^ lift a k) ^ d - (3 ^ k) ^ d) *
      (n * (2 ^ lift a k - 3 ^ k) - noteSum a k) = 0 := by
    linear_combination ((2 : ℤ) ^ lift a k - 3 ^ k) * hZ + hid
  have h1 := (mul_eq_zero.mp key).resolve_left (pow_period_ne hk hd _)
  have h2 : (2 : ℤ) ^ lift a k * n = 3 ^ k * n + noteSum a k := by linear_combination h1
  exact_mod_cast h2

/-- **A circle that closes over when gone round several times closes over when gone round
once.** -/
theorem ClosesOver.of_period {k d : ℕ} {a : ℕ → ℕ} {n : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hp : ∀ i, a (k + i) = a i) (h : ClosesOver (d * k) a n) : ClosesOver k a n := by
  unfold ClosesOver at h ⊢
  rw [lift_period hp] at h
  have hZ : ((3 : ℤ) ^ k) ^ d * n = (2 ^ lift a k) ^ d * n + noteSum a (d * k) := by
    rw [← pow_mul, ← pow_mul, mul_comm (lift a k) d, mul_comm k d]
    exact_mod_cast h
  have hid := noteSum_period hp d
  have key : (((2 : ℤ) ^ lift a k) ^ d - (3 ^ k) ^ d) *
      (n * (3 ^ k - 2 ^ lift a k) - noteSum a k) = 0 := by
    linear_combination ((2 : ℤ) ^ lift a k - 3 ^ k) * hZ + hid
  have h1 := (mul_eq_zero.mp key).resolve_left (pow_period_ne hk hd _)
  have h2 : (3 : ℤ) ^ k * n = 2 ^ lift a k * n + noteSum a k := by linear_combination h1
  exact_mod_cast h2

private theorem pow_ne {k : ℕ} (hk : 0 < k) (L : ℕ) : (2 : ℤ) ^ L - 3 ^ k ≠ 0 := by
  have h := two_pow_ne_three_pow L hk
  intro h0
  apply h
  have h1 : (2 : ℤ) ^ L = 3 ^ k := by linear_combination h0
  exact_mod_cast h1

/-- **A circle that closes still closes, on the same number, when gone round several
times.** -/
theorem Closes.period {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hk : 0 < k)
    (hp : ∀ i, a (k + i) = a i) (d : ℕ) (h : Closes k a n) : Closes (d * k) a n := by
  unfold Closes at h ⊢
  rw [lift_period hp]
  have hZ : (2 : ℤ) ^ lift a k * n = 3 ^ k * n + noteSum a k := by exact_mod_cast h
  have hid := noteSum_period hp d
  have key : ((2 : ℤ) ^ lift a k - 3 ^ k) *
      ((2 ^ lift a k) ^ d * n - (3 ^ k) ^ d * n - noteSum a (d * k)) = 0 := by
    linear_combination (((2 : ℤ) ^ lift a k) ^ d - (3 ^ k) ^ d) * hZ - hid
  have h1 := (mul_eq_zero.mp key).resolve_left (pow_ne hk _)
  have h2 : (2 : ℤ) ^ (d * lift a k) * n = 3 ^ (d * k) * n + noteSum a (d * k) := by
    rw [pow_mul', pow_mul']
    linear_combination h1
  exact_mod_cast h2

/-- **A circle that closes over still closes over, on the same number, when gone round
several times.** -/
theorem ClosesOver.period {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hk : 0 < k)
    (hp : ∀ i, a (k + i) = a i) (d : ℕ) (h : ClosesOver k a n) : ClosesOver (d * k) a n := by
  unfold ClosesOver at h ⊢
  rw [lift_period hp]
  have hZ : (3 : ℤ) ^ k * n = 2 ^ lift a k * n + noteSum a k := by exact_mod_cast h
  have hid := noteSum_period hp d
  have key : ((2 : ℤ) ^ lift a k - 3 ^ k) *
      ((3 ^ k) ^ d * n - (2 ^ lift a k) ^ d * n - noteSum a (d * k)) = 0 := by
    linear_combination (((2 : ℤ) ^ lift a k) ^ d - (3 ^ k) ^ d) * hZ - hid
  have h1 := (mul_eq_zero.mp key).resolve_left (pow_ne hk _)
  have h2 : (3 : ℤ) ^ (d * k) * n = 2 ^ (d * lift a k) * n + noteSum a (d * k) := by
    rw [pow_mul', pow_mul']
    linear_combination h1
  exact_mod_cast h2

/-! ## The evenly spaced circle, started at another link -/

theorem evenLinks_mod {k : ℕ} (hk : 0 < k) (m j : ℕ) :
    evenLinks k m (j % k) = evenLinks k m j := by
  conv_rhs => rw [← Nat.mod_add_div j k]
  unfold evenLinks
  rw [show (j % k + k * (j / k) + 1) * m = (j % k + 1) * m + k * (j / k * m) by ring,
    show (j % k + k * (j / k)) * m = j % k * m + k * (j / k * m) by ring,
    Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk, Nat.add_sub_add_right]

/-- The evenly spaced links repeat after `k`. -/
theorem evenLinks_period {k : ℕ} (hk : 0 < k) (m i : ℕ) :
    evenLinks k m (k + i) = evenLinks k m i := by
  rw [← evenLinks_mod hk m (k + i), Nat.add_mod_left, evenLinks_mod hk]

/-- A common factor of `k` and `m` does not change the links: the circle goes round more
than once. -/
theorem evenLinks_mul_left {g : ℕ} (hg : 0 < g) (k m : ℕ) :
    evenLinks (g * k) (g * m) = evenLinks k m := by
  funext i
  unfold evenLinks
  rw [show (i + 1) * (g * m) = g * ((i + 1) * m) by ring,
    show i * (g * m) = g * (i * m) by ring,
    Nat.mul_div_mul_left _ _ hg, Nat.mul_div_mul_left _ _ hg]

/-- Started at a link `r` with `r m ≡ 1 (mod k)`, note `i` of the evenly spaced circle has
the power of 2 `⌊(i m + 1) / k⌋`. -/
theorem lift_rot_evenLinks {k m r : ℕ} (hk : 0 < k) (hr : r * m % k = 1) (i : ℕ) :
    lift (rot k r (evenLinks k m)) i = (i * m + 1) / k := by
  have e : rot k r (evenLinks k m) = fun i => evenLinks k m (r + i) := by
    funext i
    exact evenLinks_mod hk m (r + i)
  have h1 := lift_shift (evenLinks k m) r i
  rw [lift_evenLinks, lift_evenLinks] at h1
  have h2 : (r + i) * m = i * m + 1 + k * (r * m / k) := by
    have := Nat.div_add_mod (r * m) k
    rw [hr] at this
    linarith
  rw [h2, Nat.add_mul_div_left _ _ hk] at h1
  rw [e]
  generalize lift (fun i => evenLinks k m (r + i)) i = u at h1 ⊢
  generalize (i * m + 1) / k = v at h1 ⊢
  generalize r * m / k = w at h1
  omega

/-- Raising `⌊i m / k⌋` to `⌊(i m + 1) / k⌋` changes a single note, the one at the index
`j` with `k ∣ j m + 1`, and raises it an octave. -/
theorem evenSum_shift {k m j : ℕ} (hj : j < k) (hdvd : k ∣ j * m + 1)
    (huniq : ∀ i, i < k → k ∣ i * m + 1 → i = j) :
    ∑ i ∈ range k, 3 ^ (k - 1 - i) * 2 ^ ((i * m + 1) / k) =
      evenSum k m + 3 ^ (k - 1 - j) * 2 ^ (j * m / k) := by
  have hterm : ∀ i ∈ range k, 3 ^ (k - 1 - i) * 2 ^ ((i * m + 1) / k) =
      3 ^ (k - 1 - i) * 2 ^ (i * m / k) +
        (if i = j then 3 ^ (k - 1 - i) * 2 ^ (i * m / k) else 0) := by
    intro i hi
    have hiff : k ∣ i * m + 1 ↔ i = j := ⟨huniq i (mem_range.mp hi), fun e => e ▸ hdvd⟩
    rw [Nat.succ_div]
    simp only [hiff]
    split_ifs with hij
    · rw [pow_succ]
      ring
    · rw [add_zero, add_zero]
  have hmem : j ∈ range k := mem_range.mpr hj
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq']
  simp only [hmem, ite_true, evenSum]

/-- With `k` and `m` free of common factors there is a start `r` with `r m ≡ 1 (mod k)`,
and exactly one index `j` below `k` with `k ∣ j m + 1`: the one note that the start
raises. -/
theorem exists_shift_index {k m : ℕ} (hk : 1 < k) (hc : Nat.Coprime k m) :
    ∃ r j, r * m % k = 1 ∧ j < k ∧ k ∣ j * m + 1 ∧ ∀ i, i < k → k ∣ i * m + 1 → i = j := by
  have hk0 : 0 < k := by omega
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hk
  have hr' : r * m % k = 1 := by rwa [mul_comm]
  have h1 : r * m ≡ 1 [MOD k] := by
    unfold Nat.ModEq
    rw [hr', Nat.mod_eq_of_lt hk]
  have hj : (k - 1) * r % k < k := Nat.mod_lt _ hk0
  have h2 : (k - 1) * r % k * m + 1 ≡ 0 [MOD k] := by
    have a1 : (k - 1) * r % k ≡ (k - 1) * r [MOD k] := Nat.mod_modEq _ _
    have a2 : (k - 1) * r % k * m ≡ (k - 1) * r * m [MOD k] := a1.mul_right m
    have a3 : (k - 1) * r * m ≡ (k - 1) * 1 [MOD k] := by
      rw [mul_assoc]
      exact h1.mul_left (k - 1)
    have a4 : (k - 1) * r % k * m + 1 ≡ (k - 1) * 1 + 1 [MOD k] := (a2.trans a3).add_right 1
    have a5 : (k - 1) * 1 + 1 = k := by omega
    rw [a5] at a4
    exact a4.trans ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl)
  have hdvd : k ∣ (k - 1) * r % k * m + 1 := (Nat.modEq_zero_iff_dvd).mp h2
  have huniq : ∀ i, i < k → k ∣ i * m + 1 → i = (k - 1) * r % k := by
    intro i hi hik
    have b1 : i * m + 1 ≡ (k - 1) * r % k * m + 1 [MOD k] :=
      ((Nat.modEq_zero_iff_dvd).mpr hik).trans h2.symm
    have b2 : i * m ≡ (k - 1) * r % k * m [MOD k] := Nat.ModEq.add_right_cancel' 1 b1
    exact (Nat.ModEq.cancel_right_of_coprime hc b2).eq_of_lt_of_lt hi hj
  exact ⟨r, (k - 1) * r % k, hr', hj, hdvd, huniq⟩

/-- **Started at the right link, the evenly spaced circle is itself with one note an octave
higher.** With `k` and `m` free of common factors, some start `r` gives notes that add up
to the evenly spaced sum plus one of its notes. -/
theorem exists_rot_evenLinks {k m : ℕ} (hk : 1 < k) (hc : Nat.Coprime k m) :
    ∃ r e f, noteSum (rot k r (evenLinks k m)) k = evenSum k m + 3 ^ e * 2 ^ f := by
  obtain ⟨r, j, hr, hj, hdvd, huniq⟩ := exists_shift_index hk hc
  refine ⟨r, k - 1 - j, j * m / k, ?_⟩
  rw [noteSum_eq_sum, ← evenSum_shift hj hdvd huniq]
  refine sum_congr rfl fun i _ => ?_
  rw [note, lift_rot_evenLinks (by omega) hr]

/-! ## The beat number is 1 -/

private theorem two_three_not_dvd {m k c : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : 2 ^ m = 3 ^ k + c ∨ 3 ^ k = 2 ^ m + c) : ¬ 2 ∣ c ∧ ¬ 3 ∣ c := by
  have e2 : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
  have e3 : 3 ∣ 3 ^ k := dvd_pow_self 3 hk.ne'
  have f2 : ¬ 2 ∣ 3 ^ k := fun hd => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
    omega
  have f3 : ¬ 3 ∣ 2 ^ m := fun hd => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
    omega
  rcases h with h | h <;> constructor <;> omega

/-- A number with no factor 2 or 3 that divides a power of 3 times a power of 2 is 1. -/
private theorem smooth_dvd {c e f : ℕ} (h2 : ¬ 2 ∣ c) (h3 : ¬ 3 ∣ c)
    (hd : c ∣ 3 ^ e * 2 ^ f) : c = 1 := by
  have c2 : Nat.Coprime c 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
  have c3 : Nat.Coprime c 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right (c3.pow_right e) (c2.pow_right f)) hd

/-- If `c` divides a sum of notes and that sum plus one note, `c` is 1. -/
private theorem beat_eq_one {c n n' S e f : ℕ} (h2 : ¬ 2 ∣ c) (h3 : ¬ 3 ∣ c)
    (h : c * n = S) (h' : c * n' = S + 3 ^ e * 2 ^ f) : c = 1 := by
  refine smooth_dvd (e := e) (f := f) h2 h3 ?_
  have h1 : c ∣ c * n + 3 ^ e * 2 ^ f := by
    rw [h, ← h']
    exact dvd_mul_right c n'
  exact (Nat.dvd_add_right (dvd_mul_right c n)).mp h1

private theorem evenSum_one (m : ℕ) : evenSum 1 m = 1 := by simp [evenSum]

/-- **An evenly spaced circle that closes, with `k` and `m` free of common factors, has
beat number 1.** -/
theorem evenLinks_closes_coprime {k m n : ℕ} (hk : 0 < k) (hc : Nat.Coprime k m)
    (h : Closes k (evenLinks k m) n) : 2 ^ m = 3 ^ k + 1 := by
  have h0 : 2 ^ m * n = 3 ^ k * n + evenSum k m := by
    have h' := h
    unfold Closes at h'
    rwa [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSum_evenLinks] at h'
  have hE : 0 < evenSum k m := by
    rw [← noteSum_evenLinks]
    exact noteSum_pos _ hk
  have hlt : 3 ^ k < 2 ^ m := by
    by_contra hge
    have := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
    omega
  obtain ⟨c, hcdef⟩ := Nat.exists_eq_add_of_le hlt.le
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : 0 < 3 ^ k := by positivity
      rw [pow_zero] at hlt
      omega
    · exact hm
  obtain ⟨h2, h3⟩ := two_three_not_dvd hm hk (Or.inl hcdef)
  have hcn : c * n = evenSum k m := by
    rw [hcdef] at h0
    linarith
  suffices hc1 : c = 1 by rw [hcdef, hc1]
  rcases Nat.lt_or_ge 1 k with hk2 | hk1
  · obtain ⟨r, e, f, hrot⟩ := exists_rot_evenLinks hk2 hc
    obtain ⟨x, hx0, hxk, hch⟩ := h.chain
    have hret : rot k r x k = rot k r x 0 := by simp [Collatz.rot]
    have hcl := (hch.rotate hk (hxk.trans hx0.symm) r).closes hret
    unfold Closes at hcl
    rw [lift_rot_period, lift_evenLinks, Nat.mul_div_cancel_left m hk, hrot, hcdef] at hcl
    exact beat_eq_one h2 h3 hcn (n' := rot k r x 0) (by linarith)
  · have hk1' : k = 1 := by omega
    subst hk1'
    rw [evenSum_one] at hcn
    exact Nat.dvd_one.mp ⟨n, hcn.symm⟩

/-- **An evenly spaced circle that closes over, with `k` and `m` free of common factors,
has beat number 1.** -/
theorem evenLinks_closesOver_coprime {k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hc : Nat.Coprime k m) (h : ClosesOver k (evenLinks k m) n) : 3 ^ k = 2 ^ m + 1 := by
  have h0 : 3 ^ k * n = 2 ^ m * n + evenSum k m := by
    have h' := h
    unfold ClosesOver at h'
    rwa [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSum_evenLinks] at h'
  have hE : 0 < evenSum k m := by
    rw [← noteSum_evenLinks]
    exact noteSum_pos _ hk
  have hlt : 2 ^ m < 3 ^ k := by
    by_contra hge
    have := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
    omega
  obtain ⟨c, hcdef⟩ := Nat.exists_eq_add_of_le hlt.le
  obtain ⟨h2, h3⟩ := two_three_not_dvd hm hk (Or.inr hcdef)
  have hcn : c * n = evenSum k m := by
    rw [hcdef] at h0
    linarith
  suffices hc1 : c = 1 by rw [hcdef, hc1]
  rcases Nat.lt_or_ge 1 k with hk2 | hk1
  · obtain ⟨r, e, f, hrot⟩ := exists_rot_evenLinks hk2 hc
    obtain ⟨x, hx0, hxk, hch⟩ := h.chain
    have hret : rot k r x k = rot k r x 0 := by simp [Collatz.rot]
    have hcl := (hch.rotate hk (hxk.trans hx0.symm) r).closes hret
    unfold ClosesOver at hcl
    rw [lift_rot_period, lift_evenLinks, Nat.mul_div_cancel_left m hk, hrot, hcdef] at hcl
    exact beat_eq_one h2 h3 hcn (n' := rot k r x 0) (by linarith)
  · have hk1' : k = 1 := by omega
    subst hk1'
    rw [evenSum_one] at hcn
    exact Nat.dvd_one.mp ⟨n, hcn.symm⟩

/-! ## The result -/

/-- **An evenly spaced circle closes only when it is the circle of 4ths, on 1.** -/
theorem evenLinks_closes {k m n : ℕ} (hk : 0 < k) (h : Closes k (evenLinks k m) n) :
    m = 2 * k ∧ n = 1 := by
  obtain ⟨g, k', m', hg, hco, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left m hk)
  have hk' : 0 < k' := Nat.pos_of_mul_pos_right hk
  rw [mul_comm k' g, mul_comm m' g, evenLinks_mul_left hg] at h
  have h1 := Closes.of_period hk' hg (evenLinks_period hk' m') h
  rcases two_pow_eq_three_pow_succ (evenLinks_closes_coprime hk' hco h1) with
    ⟨_, hk0⟩ | ⟨rfl, rfl⟩
  · omega
  · refine ⟨by ring, ?_⟩
    unfold Closes at h1
    rw [lift_evenLinks, noteSum_evenLinks, evenSum_one] at h1
    norm_num at h1
    omega

/-- **An evenly spaced circle closes over only when it is the circle of 5ths, on 1, or the
circle of whole tones, on 5.** -/
theorem evenLinks_closesOver {k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (h : ClosesOver k (evenLinks k m) n) : (m = k ∧ n = 1) ∨ (2 * m = 3 * k ∧ n = 5) := by
  obtain ⟨g, k', m', hg, hco, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left m hk)
  have hk' : 0 < k' := Nat.pos_of_mul_pos_right hk
  have hm' : 0 < m' := Nat.pos_of_mul_pos_right hm
  rw [mul_comm k' g, mul_comm m' g, evenLinks_mul_left hg] at h
  have h1 := ClosesOver.of_period hk' hg (evenLinks_period hk' m') h
  rcases three_pow_eq_two_pow_succ (evenLinks_closesOver_coprime hk' hm' hco h1) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    unfold ClosesOver at h1
    rw [lift_evenLinks, noteSum_evenLinks, evenSum_one] at h1
    norm_num at h1
    omega
  · refine Or.inr ⟨by ring, ?_⟩
    unfold ClosesOver at h1
    rw [lift_evenLinks, noteSum_evenLinks] at h1
    norm_num [evenSum, Finset.sum_range_succ] at h1
    omega

/-- With twice as many octaves as links, every evenly spaced link is a 4th. -/
theorem evenLinks_fourths {k : ℕ} (hk : 0 < k) (i : ℕ) : evenLinks k (2 * k) i = 2 := by
  unfold evenLinks
  rw [show (i + 1) * (2 * k) = 2 * (i + 1) * k by ring, show i * (2 * k) = 2 * i * k by ring,
    Nat.mul_div_cancel _ hk, Nat.mul_div_cancel _ hk]
  omega

/-- **An evenly spaced circle closes exactly when it is the circle of 4ths, and then on
1.** -/
theorem evenLinks_closes_iff {k m n : ℕ} (hk : 0 < k) :
    Closes k (evenLinks k m) n ↔ m = 2 * k ∧ n = 1 := by
  refine ⟨evenLinks_closes hk, ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [funext (evenLinks_fourths hk)]
  exact fourths_close k

/-- **An evenly spaced circle closes over exactly when it is the circle of 5ths, and then
on 1, or the circle of whole tones, and then on 5.** -/
theorem evenLinks_closesOver_iff {k m n : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ClosesOver k (evenLinks k m) n ↔ (m = k ∧ n = 1) ∨ (2 * m = 3 * k ∧ n = 5) := by
  refine ⟨evenLinks_closesOver hk hm, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
  · have h1 : ClosesOver 1 (evenLinks 1 1) 1 := by decide
    have h2 := h1.period (by norm_num) (evenLinks_period (by norm_num) 1) m
    rwa [← evenLinks_mul_left hk 1 1, mul_one] at h2
  · obtain ⟨d, rfl⟩ : ∃ d, k = 2 * d := ⟨k / 2, by omega⟩
    obtain rfl : m = 3 * d := by omega
    have hd : 0 < d := by omega
    have h1 : ClosesOver 2 (evenLinks 2 3) 5 := by decide
    have h2 := h1.period (by norm_num) (evenLinks_period (by norm_num) 3) d
    rwa [← evenLinks_mul_left hd 2 3, mul_comm d 2, mul_comm d 3] at h2

/-- **The circle conjecture holds for every evenly spaced circle.** -/
theorem circleConjecture_even {k m n : ℕ} (hk : 0 < k) (h : Closes k (evenLinks k m) n) :
    ∀ i, i < k → evenLinks k m i = 2 := by
  obtain ⟨rfl, -⟩ := evenLinks_closes hk h
  exact fun i _ => evenLinks_fourths hk i

/-- **The mirror conjecture holds for every evenly spaced circle.** -/
theorem mirrorConjecture_even {k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (h : ClosesOver k (evenLinks k m) n) : n ∈ knownM := by
  rcases evenLinks_closesOver hk hm h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

end Collatz

end TuningLean
