import Mathlib
import TuningLean.CollatzEvenCloses

/-!
# Any interval: the evenly spaced circle closes exactly when its comma is superparticular

`CollatzEvenCloses.lean` settles the evenly spaced circle of 5ths. This file does the same
for a circle of any interval `p/q` against the octave, with `p` odd and `p`, `q` free of
common factors (the factors of 2 are left to the octaves).

**The circle.** Link `j` leads from a member `x` to the next member `x'` with
`2^(a j) q x' = p x + 1`: the `q`th harmonic of the next member, raised `a j` octaves, is
one beat above the `p`th harmonic of this one (`ChainI`). So each interval `p/q` is one beat
wide. `ChainOverI` is the same with the interval one beat narrow. Note `i` of the circle is
`p^(k-1-i) q^i 2^(lift a i)`, and the two sides of its comma are `2^m q^k` and `p^k`. With
`p = 3` and `q = 1` this is the circle of `Collatz.lean` (`closesI_three_one`,
`closesOverI_three_one`).

**The result.** With `k` and `m` free of common factors:

* `evenLinks_closesI_iff`: the evenly spaced circle closes exactly when
  `2^m q^k = p^k + 1`, and then on the sum of its notes.
* `evenLinks_closesOverI_iff`: it closes over exactly when `p^k = 2^m q^k + 1`, and then
  on the sum of its notes.

* `evenSumI_coprime`: more is true. The sum of the notes and the difference between the two
  sides of the comma have no common factor at all. Closing needs the difference to divide
  the sum, so the two results above follow from this one.

So it closes by beats exactly when the two sides of its comma differ by one: when the comma
is superparticular, `(n + 1) / n`. For one interval those are the superparticular intervals
themselves. For more than one they are rare: `9/8` from two 5ths, `50/49` from two
tritones `7/5` (`tritones_close`), `289/288` from two tritones `17/12`
(`tritones_closeOver`).

**The mechanism** is that of `CollatzEvenCloses.lean`, by a shorter route. Let `f s` be the
sum of the notes with `⌊(i m + s) / k⌋` octaves on note `i` (`evenSumI`). One link on,
`q f (s + m) = p f s + (beat number) 2^⌊s/k⌋` (`evenSumI_step`), so a common factor of the
beat number and `f 0` divides every `f (r m)`. Some `r m` is one more than a multiple of
`k`, and `f 1` is `f 0` plus a single note. A beat number has no factor in common with `2`,
`p` or `q`, so the common factor is 1 (`common_factor_eq_one`).

**Only the octave.** The single raised note differs from itself by one octave, a factor of
2, so the difference is the note. With another period `P` the difference is `P - 1` times
the note, and the beat number need only divide `P - 1`. The exceptions are real
(`tritave_example`): with 5 against 3, the members 4 and 7 form a cycle whose beat number
is 2.

Circles where `k` and `m` share a factor go round a smaller circle several times. That
reduction is in `CollatzCoverage.lean`, and the circles of two notes are in
`CollatzTwoNotes.lean`.
-/

open Finset

namespace TuningLean

namespace Collatz

/-! ## Circles of any interval -/

/-- The sum of the notes of a circle of `k` links of the interval `p/q`: note `i` is
`p^(k-1-i) q^i 2^(lift a i)`. -/
def noteSumI (p q : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => p * noteSumI p q a k + q ^ k * 2 ^ lift a k

@[simp] theorem noteSumI_zero (p q : ℕ) (a : ℕ → ℕ) : noteSumI p q a 0 = 0 := rfl

theorem noteSumI_succ (p q : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    noteSumI p q a (k + 1) = p * noteSumI p q a k + q ^ k * 2 ^ lift a k := rfl

theorem noteSumI_eq_sum (p q : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    noteSumI p q a k = ∑ i ∈ range k, p ^ (k - 1 - i) * q ^ i * 2 ^ lift a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, noteSumI_succ, ih, mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i < k := mem_range.mp hi
      have e : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [e, pow_succ]
      ring
    · simp

/-- For the 5th, these are the notes of `Collatz.lean`. -/
theorem noteSumI_three_one (a : ℕ → ℕ) (k : ℕ) : noteSumI 3 1 a k = noteSum a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [noteSumI_succ, noteSum_succ, ih, one_pow, one_mul]

/-- The circle of `k` links of the interval `p/q` **closes on `n`**, each interval one beat
wide: `2^m q^k n = p^k n + (the sum of the notes)`. -/
def ClosesI (p q k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  2 ^ lift a k * q ^ k * n = p ^ k * n + noteSumI p q a k

/-- The circle **closes over on `n`**, each interval one beat narrow:
`p^k n = 2^m q^k n + (the sum of the notes)`. -/
def ClosesOverI (p q k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  p ^ k * n = 2 ^ lift a k * q ^ k * n + noteSumI p q a k

instance (p q k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Decidable (ClosesI p q k a n) := by
  unfold ClosesI
  infer_instance

instance (p q k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Decidable (ClosesOverI p q k a n) := by
  unfold ClosesOverI
  infer_instance

theorem closesI_three_one {k : ℕ} {a : ℕ → ℕ} {n : ℕ} : ClosesI 3 1 k a n ↔ Closes k a n := by
  unfold ClosesI Closes
  rw [noteSumI_three_one, one_pow, mul_one]

theorem closesOverI_three_one {k : ℕ} {a : ℕ → ℕ} {n : ℕ} :
    ClosesOverI 3 1 k a n ↔ ClosesOver k a n := by
  unfold ClosesOverI ClosesOver
  rw [noteSumI_three_one, one_pow, mul_one]

/-! ## The chain of members -/

/-- A chain of `k` intervals `p/q`, each one beat wide: the `q`th harmonic of the next
member, raised `a j` octaves, is one above the `p`th harmonic of this member. -/
def ChainI (p q k : ℕ) (a x : ℕ → ℕ) : Prop :=
  ∀ j, j < k → 2 ^ a j * q * x (j + 1) = p * x j + 1

/-- The same with each interval one beat narrow. -/
def ChainOverI (p q k : ℕ) (a x : ℕ → ℕ) : Prop :=
  ∀ j, j < k → 2 ^ a j * q * x (j + 1) + 1 = p * x j

theorem ChainI.reach {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) :
    ∀ j, j ≤ k → 2 ^ lift a j * q ^ j * x j = p ^ j * x 0 + noteSumI p q a j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [lift_succ, noteSumI_succ]
    calc 2 ^ (lift a j + a j) * q ^ (j + 1) * x (j + 1)
        = 2 ^ lift a j * q ^ j * (2 ^ a j * q * x (j + 1)) := by ring
      _ = 2 ^ lift a j * q ^ j * (p * x j + 1) := by rw [h2]
      _ = p * (2 ^ lift a j * q ^ j * x j) + q ^ j * 2 ^ lift a j := by ring
      _ = p * (p ^ j * x 0 + noteSumI p q a j) + q ^ j * 2 ^ lift a j := by rw [h1]
      _ = p ^ (j + 1) * x 0 + (p * noteSumI p q a j + q ^ j * 2 ^ lift a j) := by ring

/-- A chain that returns to its first member is a circle that closes on it. -/
theorem ChainI.closes {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainI p q k a x) (hk : x k = x 0) :
    ClosesI p q k a (x 0) := by
  have h1 := h.reach k le_rfl
  rw [hk] at h1
  exact h1

theorem ChainOverI.reach {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x) :
    ∀ j, j ≤ k → p ^ j * x 0 = 2 ^ lift a j * q ^ j * x j + noteSumI p q a j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [lift_succ, noteSumI_succ]
    calc p ^ (j + 1) * x 0
        = p * (p ^ j * x 0) := by ring
      _ = p * (2 ^ lift a j * q ^ j * x j + noteSumI p q a j) := by rw [h1]
      _ = 2 ^ lift a j * q ^ j * (p * x j) + p * noteSumI p q a j := by ring
      _ = 2 ^ lift a j * q ^ j * (2 ^ a j * q * x (j + 1) + 1) + p * noteSumI p q a j := by
          rw [h2]
      _ = 2 ^ (lift a j + a j) * q ^ (j + 1) * x (j + 1) +
            (p * noteSumI p q a j + q ^ j * 2 ^ lift a j) := by ring

/-- A narrow chain that returns to its first member is a circle that closes over on it. -/
theorem ChainOverI.closes {p q k : ℕ} {a x : ℕ → ℕ} (h : ChainOverI p q k a x)
    (hk : x k = x 0) : ClosesOverI p q k a (x 0) := by
  have h1 := h.reach k le_rfl
  rw [hk] at h1
  exact h1

/-! ## The evenly spaced circle, a part of a step along -/

/-- The sum of the notes of the evenly spaced circle of the interval `p/q`, with
`⌊(i m + s) / k⌋` octaves on note `i`. With `s = 0` it is the evenly spaced circle. -/
def evenSumI (p q k m s : ℕ) : ℕ :=
  ∑ i ∈ range k, p ^ (k - 1 - i) * q ^ i * 2 ^ ((i * m + s) / k)

theorem noteSumI_evenLinks (p q k m : ℕ) :
    noteSumI p q (evenLinks k m) k = evenSumI p q k m 0 := by
  rw [noteSumI_eq_sum, evenSumI]
  refine sum_congr rfl fun i _ => ?_
  rw [lift_evenLinks, add_zero]

/-- **One link on.** `q f (s + m) = p f s + (2^m q^k - p^k) 2^⌊s/k⌋`, written without the
subtraction. -/
theorem evenSumI_step (p q : ℕ) {k : ℕ} (hk : 0 < k) (m s : ℕ) :
    q * evenSumI p q k m (s + m) + p ^ k * 2 ^ (s / k) =
      p * evenSumI p q k m s + q ^ k * 2 ^ m * 2 ^ (s / k) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, G j = p ^ (k - j) * q ^ j * 2 ^ ((j * m + s) / k) :=
    ⟨_, fun _ => rfl⟩
  have hL : q * evenSumI p q k m (s + m) = ∑ i ∈ range k, G (i + 1) := by
    rw [evenSumI, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hG, show (i + 1) * m + s = i * m + (s + m) by ring,
      show k - (i + 1) = k - 1 - i by omega, pow_succ]
    ring
  have hR : p * evenSumI p q k m s = ∑ i ∈ range k, G i := by
    rw [evenSumI, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < k := mem_range.mp hi
    rw [hG, show k - i = (k - 1 - i) + 1 by omega, pow_succ]
    ring
  have h0 : G 0 = p ^ k * 2 ^ (s / k) := by
    rw [hG]
    simp
  have hk' : G k = q ^ k * 2 ^ m * 2 ^ (s / k) := by
    rw [hG, Nat.sub_self, pow_zero, one_mul, Nat.mul_add_div hk, pow_add]
    ring
  have hsum : ∑ i ∈ range k, G (i + 1) + G 0 = ∑ i ∈ range k, G i + G k := by
    rw [← sum_range_succ', sum_range_succ]
  rw [hL, hR, ← h0, ← hk']
  exact hsum

/-- A whole step along raises every note an octave. -/
theorem evenSumI_add_mul (p q : ℕ) {k : ℕ} (hk : 0 < k) (m s t : ℕ) :
    evenSumI p q k m (s + k * t) = 2 ^ t * evenSumI p q k m s := by
  rw [evenSumI, evenSumI, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_assoc, Nat.add_mul_div_left _ _ hk, pow_add]
  ring

/-- **A `k`th of a step along raises a single note an octave**: the one at the index `j`
with `k ∣ j m + 1`. -/
theorem evenSumI_one (p q : ℕ) {k m j : ℕ} (hj : j < k) (hdvd : k ∣ j * m + 1)
    (huniq : ∀ i, i < k → k ∣ i * m + 1 → i = j) :
    evenSumI p q k m 1 =
      evenSumI p q k m 0 + p ^ (k - 1 - j) * q ^ j * 2 ^ (j * m / k) := by
  have hterm : ∀ i ∈ range k, p ^ (k - 1 - i) * q ^ i * 2 ^ ((i * m + 1) / k) =
      p ^ (k - 1 - i) * q ^ i * 2 ^ ((i * m + 0) / k) +
        (if i = j then p ^ (k - 1 - i) * q ^ i * 2 ^ (i * m / k) else 0) := by
    intro i hi
    have hiff : k ∣ i * m + 1 ↔ i = j := ⟨huniq i (mem_range.mp hi), fun e => e ▸ hdvd⟩
    rw [Nat.succ_div, add_zero]
    simp only [hiff]
    split_ifs with hij
    · rw [pow_succ]
      ring
    · rw [add_zero, add_zero]
  have hmem : j ∈ range k := mem_range.mpr hj
  rw [evenSumI, evenSumI, sum_congr rfl hterm, sum_add_distrib, sum_ite_eq']
  simp only [hmem, ite_true]

/-! ## The beat number is 1 -/

private theorem coprime_of_add_left {A P c x : ℕ} (h : A = P + c) (hx : x ∣ A)
    (hco : Nat.Coprime P x) : Nat.Coprime c x := by
  have hd1 : Nat.gcd c x ∣ c := Nat.gcd_dvd_left c x
  have hd2 : Nat.gcd c x ∣ x := Nat.gcd_dvd_right c x
  have hd3 : Nat.gcd c x ∣ P := by
    have hA : Nat.gcd c x ∣ P + c := by
      rw [← h]
      exact hd2.trans hx
    exact (Nat.dvd_add_left hd1).mp hA
  have hd4 : Nat.gcd c x ∣ Nat.gcd P x := Nat.dvd_gcd hd3 hd2
  rw [hco.gcd_eq_one] at hd4
  exact Nat.dvd_one.mp hd4

private theorem coprime_of_add_right {A P c x : ℕ} (h : A = P + c) (hx : x ∣ P)
    (hco : Nat.Coprime A x) : Nat.Coprime c x := by
  have hd1 : Nat.gcd c x ∣ c := Nat.gcd_dvd_left c x
  have hd2 : Nat.gcd c x ∣ x := Nat.gcd_dvd_right c x
  have hd3 : Nat.gcd c x ∣ A := by
    rw [h]
    exact dvd_add (hd2.trans hx) hd1
  have hd4 : Nat.gcd c x ∣ Nat.gcd A x := Nat.dvd_gcd hd3 hd2
  rw [hco.gcd_eq_one] at hd4
  exact Nat.dvd_one.mp hd4

/-- A common factor of the beat number and the evenly spaced sum divides the sum at every
link. -/
private theorem dvd_evenSumI_mul {p q k m c g : ℕ} (hk : 0 < k) (hgq : Nat.Coprime g q)
    (hB : 2 ^ m * q ^ k = p ^ k + c ∨ p ^ k = 2 ^ m * q ^ k + c) (hgc : g ∣ c)
    (hd : g ∣ evenSumI p q k m 0) : ∀ r, g ∣ evenSumI p q k m (r * m) := by
  intro r
  induction r with
  | zero => simpa using hd
  | succ r ih =>
    have hstep := evenSumI_step p q hk m (r * m)
    rw [show (r + 1) * m = r * m + m by ring]
    refine hgq.dvd_of_dvd_mul_left ?_
    rcases hB with hB | hB
    · have hB' : q ^ k * 2 ^ m = p ^ k + c := by rw [mul_comm]; exact hB
      have e : q * evenSumI p q k m (r * m + m) =
          p * evenSumI p q k m (r * m) + c * 2 ^ (r * m / k) := by
        rw [hB'] at hstep
        linarith
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left ih p) (Dvd.dvd.mul_right hgc _)
    · have e : q * evenSumI p q k m (r * m + m) + c * 2 ^ (r * m / k) =
          p * evenSumI p q k m (r * m) := by
        rw [hB] at hstep
        linarith
      have h1 : g ∣ q * evenSumI p q k m (r * m + m) + c * 2 ^ (r * m / k) := by
        rw [e]
        exact Dvd.dvd.mul_left ih p
      exact (Nat.dvd_add_left (Dvd.dvd.mul_right hgc _)).mp h1

/-- **A common factor of the beat number and the sum of the notes of the evenly spaced
circle is 1**, when it has no factor in common with `2`, `p` or `q`. Here `c` is the beat
number: the difference between the two sides of the comma, whichever is larger. -/
theorem common_factor_eq_one {p q k m c g : ℕ} (hk : 0 < k) (hkm : Nat.Coprime k m)
    (hg2 : Nat.Coprime g 2) (hgp : Nat.Coprime g p) (hgq : Nat.Coprime g q)
    (hB : 2 ^ m * q ^ k = p ^ k + c ∨ p ^ k = 2 ^ m * q ^ k + c) (hgc : g ∣ c)
    (hd : g ∣ evenSumI p q k m 0) : g = 1 := by
  rcases Nat.lt_or_ge 1 k with hk2 | hk1
  · obtain ⟨r, j, hr, hj, hdvd, huniq⟩ := exists_shift_index hk2 hkm
    have h1 := dvd_evenSumI_mul hk hgq hB hgc hd r
    have e : r * m = 1 + k * (r * m / k) := by
      have := Nat.div_add_mod (r * m) k
      rw [hr] at this
      linarith
    rw [e, evenSumI_add_mul p q hk] at h1
    have h2 : g ∣ evenSumI p q k m 1 := (hg2.pow_right _).dvd_of_dvd_mul_left h1
    rw [evenSumI_one p q hj hdvd huniq] at h2
    have h3 : g ∣ p ^ (k - 1 - j) * q ^ j * 2 ^ (j * m / k) := (Nat.dvd_add_right hd).mp h2
    exact Nat.Coprime.eq_one_of_dvd
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (hgp.pow_right _) (hgq.pow_right _))
        (hg2.pow_right _)) h3
  · have hk1' : k = 1 := by omega
    subst hk1'
    have e1 : evenSumI p q 1 m 0 = 1 := by simp [evenSumI]
    rw [e1] at hd
    exact Nat.dvd_one.mp hd

/-- **A beat number that divides the sum of the notes of the evenly spaced circle is 1.**
Here `c` is the difference between the two sides of the comma, whichever is larger, and
has no factor in common with `2`, `p` or `q`. -/
theorem beatI_eq_one {p q k m c : ℕ} (hk : 0 < k) (hkm : Nat.Coprime k m)
    (hc2 : Nat.Coprime c 2) (hcp : Nat.Coprime c p) (hcq : Nat.Coprime c q)
    (hB : 2 ^ m * q ^ k = p ^ k + c ∨ p ^ k = 2 ^ m * q ^ k + c)
    (hd : c ∣ evenSumI p q k m 0) : c = 1 :=
  common_factor_eq_one hk hkm hc2 hcp hcq hB dvd_rfl hd

/-- A beat number has no factor in common with `2`, `p` or `q`. -/
theorem beatI_coprime {p q k m c : ℕ} (hk : 0 < k) (hm : 0 < m) (hp : ¬ 2 ∣ p)
    (hpq : Nat.Coprime p q)
    (hB : 2 ^ m * q ^ k = p ^ k + c ∨ p ^ k = 2 ^ m * q ^ k + c) :
    Nat.Coprime c 2 ∧ Nat.Coprime c p ∧ Nat.Coprime c q := by
  have hp2 : Nat.Coprime p 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hp).symm
  have hA : Nat.Coprime (2 ^ m * q ^ k) p :=
    (Nat.Coprime.mul_right (hp2.pow_right m) (hpq.pow_right k)).symm
  have h2 : 2 ∣ 2 ^ m * q ^ k := Dvd.dvd.mul_right (dvd_pow_self 2 hm.ne') _
  have hq : q ∣ 2 ^ m * q ^ k := Dvd.dvd.mul_left (dvd_pow_self q hk.ne') _
  rcases hB with hB | hB
  · exact ⟨coprime_of_add_left hB h2 (hp2.pow_left k),
      coprime_of_add_right hB (dvd_pow_self p hk.ne') hA,
      coprime_of_add_left hB hq (hpq.pow_left k)⟩
  · exact ⟨coprime_of_add_right hB h2 (hp2.pow_left k),
      coprime_of_add_left hB (dvd_pow_self p hk.ne') hA,
      coprime_of_add_right hB hq (hpq.pow_left k)⟩

/-- **Coprime counts give a coprime sum and difference.** When the links `k` and the
octaves `m` have no common factor, the sum of the notes of the evenly spaced circle and the
difference `c` between the two sides of its comma have no common factor. -/
theorem evenSumI_coprime {p q k m c : ℕ} (hk : 0 < k) (hm : 0 < m) (hkm : Nat.Coprime k m)
    (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (hB : 2 ^ m * q ^ k = p ^ k + c ∨ p ^ k = 2 ^ m * q ^ k + c) :
    Nat.Coprime (evenSumI p q k m 0) c := by
  obtain ⟨hc2, hcp, hcq⟩ := beatI_coprime hk hm hp hpq hB
  have hgc : Nat.gcd (evenSumI p q k m 0) c ∣ c := Nat.gcd_dvd_right _ _
  exact common_factor_eq_one hk hkm (Nat.Coprime.coprime_dvd_left hgc hc2)
    (Nat.Coprime.coprime_dvd_left hgc hcp) (Nat.Coprime.coprime_dvd_left hgc hcq) hB hgc
    (Nat.gcd_dvd_left _ _)

private theorem evenSumI_pos {p : ℕ} (hp : 0 < p) (q : ℕ) {k : ℕ} (hk : 0 < k) (m s : ℕ) :
    0 < evenSumI p q k m s := by
  unfold evenSumI
  refine sum_pos' (fun i _ => Nat.zero_le _) ⟨0, mem_range.mpr hk, ?_⟩
  have h1 : 0 < p ^ (k - 1 - 0) := pow_pos hp _
  have h2 : 0 < q ^ 0 := by simp
  have h3 : 0 < 2 ^ ((0 * m + s) / k) := by positivity
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

/-! ## The result -/

/-- **An evenly spaced circle of any interval that closes has a comma whose two sides
differ by one.** -/
theorem evenLinks_closesI {p q k m n : ℕ} (hk : 0 < k) (hm : 0 < m) (hkm : Nat.Coprime k m)
    (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) (h : ClosesI p q k (evenLinks k m) n) :
    2 ^ m * q ^ k = p ^ k + 1 := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact hp (dvd_zero 2))
  have hp2 : Nat.Coprime p 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hp).symm
  have h0 : 2 ^ m * q ^ k * n = p ^ k * n + evenSumI p q k m 0 := by
    have h' := h
    unfold ClosesI at h'
    rwa [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks] at h'
  have hE := evenSumI_pos hp0 q hk m 0
  have hlt : p ^ k < 2 ^ m * q ^ k := by
    by_contra hge
    have := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
    omega
  obtain ⟨c, hcdef⟩ := Nat.exists_eq_add_of_le hlt.le
  have hcn : c * n = evenSumI p q k m 0 := by
    rw [hcdef] at h0
    linarith
  have hA : Nat.Coprime (2 ^ m * q ^ k) p :=
    (Nat.Coprime.mul_right (hp2.pow_right m) (hpq.pow_right k)).symm
  have hc2 : Nat.Coprime c 2 :=
    coprime_of_add_left hcdef (Dvd.dvd.mul_right (dvd_pow_self 2 hm.ne') _) (hp2.pow_left k)
  have hcq : Nat.Coprime c q :=
    coprime_of_add_left hcdef (Dvd.dvd.mul_left (dvd_pow_self q hk.ne') _) (hpq.pow_left k)
  have hcp : Nat.Coprime c p := coprime_of_add_right hcdef (dvd_pow_self p hk.ne') hA
  have hc1 := beatI_eq_one hk hkm hc2 hcp hcq (Or.inl hcdef) ⟨n, hcn.symm⟩
  rw [hcdef, hc1]

/-- **An evenly spaced circle of any interval that closes over has a comma whose two sides
differ by one.** -/
theorem evenLinks_closesOverI {p q k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (h : ClosesOverI p q k (evenLinks k m) n) : p ^ k = 2 ^ m * q ^ k + 1 := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact hp (dvd_zero 2))
  have hp2 : Nat.Coprime p 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hp).symm
  have h0 : p ^ k * n = 2 ^ m * q ^ k * n + evenSumI p q k m 0 := by
    have h' := h
    unfold ClosesOverI at h'
    rwa [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks] at h'
  have hE := evenSumI_pos hp0 q hk m 0
  have hlt : 2 ^ m * q ^ k < p ^ k := by
    by_contra hge
    have := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
    omega
  obtain ⟨c, hcdef⟩ := Nat.exists_eq_add_of_le hlt.le
  have hcn : c * n = evenSumI p q k m 0 := by
    rw [hcdef] at h0
    linarith
  have hA : Nat.Coprime (2 ^ m * q ^ k) p :=
    (Nat.Coprime.mul_right (hp2.pow_right m) (hpq.pow_right k)).symm
  have hc2 : Nat.Coprime c 2 :=
    coprime_of_add_right hcdef (Dvd.dvd.mul_right (dvd_pow_self 2 hm.ne') _) (hp2.pow_left k)
  have hcq : Nat.Coprime c q :=
    coprime_of_add_right hcdef (Dvd.dvd.mul_left (dvd_pow_self q hk.ne') _) (hpq.pow_left k)
  have hcp : Nat.Coprime c p := coprime_of_add_left hcdef (dvd_pow_self p hk.ne') hA
  have hc1 := beatI_eq_one hk hkm hc2 hcp hcq (Or.inr hcdef) ⟨n, hcn.symm⟩
  rw [hcdef, hc1]

/-- **The evenly spaced circle of any interval closes exactly when its comma is
superparticular with the octaves on top**, and then on the sum of its notes. -/
theorem evenLinks_closesI_iff {p q k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    ClosesI p q k (evenLinks k m) n ↔
      2 ^ m * q ^ k = p ^ k + 1 ∧ n = evenSumI p q k m 0 := by
  constructor
  · intro h
    have h1 := evenLinks_closesI hk hm hkm hp hpq h
    refine ⟨h1, ?_⟩
    unfold ClosesI at h
    rw [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks, h1] at h
    linarith
  · rintro ⟨h1, rfl⟩
    unfold ClosesI
    rw [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks, h1]
    ring

/-- **The evenly spaced circle of any interval closes over exactly when its comma is
superparticular with the intervals on top**, and then on the sum of its notes. -/
theorem evenLinks_closesOverI_iff {p q k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    ClosesOverI p q k (evenLinks k m) n ↔
      p ^ k = 2 ^ m * q ^ k + 1 ∧ n = evenSumI p q k m 0 := by
  constructor
  · intro h
    have h1 := evenLinks_closesOverI hk hm hkm hp hpq h
    refine ⟨h1, ?_⟩
    unfold ClosesOverI at h
    rw [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks, h1] at h
    linarith
  · rintro ⟨h1, rfl⟩
    unfold ClosesOverI
    rw [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks, h1]
    ring

/-- A chain of evenly spaced intervals, each one beat wide, returns to its start only if
the two sides of its comma differ by one. -/
theorem ChainI.even_superparticular {p q k m : ℕ} {x : ℕ → ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (h : ChainI p q k (evenLinks k m) x) (hc : x k = x 0) : 2 ^ m * q ^ k = p ^ k + 1 :=
  evenLinks_closesI hk hm hkm hp hpq (h.closes hc)

/-- A chain of evenly spaced intervals, each one beat narrow, returns to its start only if
the two sides of its comma differ by one. -/
theorem ChainOverI.even_superparticular {p q k m : ℕ} {x : ℕ → ℕ} (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (h : ChainOverI p q k (evenLinks k m) x) (hc : x k = x 0) :
    p ^ k = 2 ^ m * q ^ k + 1 :=
  evenLinks_closesOverI hk hm hkm hp hpq (h.closes hc)

/-! ## Particular circles -/

/-- Two tritones `7/5`, each one beat wide, make an octave: the members are 12 and 17, and
the comma is `50/49`. -/
theorem tritones_close : ClosesI 7 5 2 (evenLinks 2 1) 12 := by decide

/-- Two tritones `17/12`, each one beat narrow, make an octave: the members are 29 and 41,
and the comma is `289/288`. -/
theorem tritones_closeOver : ClosesOverI 17 3 2 (evenLinks 2 5) 29 := by decide

/-- The major third `5/4`, one beat narrow, closes over on 1: the 5th harmonic of 1, less
one beat, is 1 raised two octaves. The comma is `5/4` itself. -/
theorem third_closeOver : ClosesOverI 5 1 1 (evenLinks 1 2) 1 := by decide

/-- **Another period is different.** With 5 against 3 in place of the octave, the members 4
and 7 form a cycle (`3 · 7 = 5 · 4 + 1` and `9 · 4 = 5 · 7 + 1`) whose beat number
`3^3 - 5^2` is 2, not 1. -/
theorem tritave_example : 3 ^ 1 * 7 = 5 * 4 + 1 ∧ 3 ^ 2 * 4 = 5 * 7 + 1 ∧ 3 ^ 3 = 5 ^ 2 + 2 := by
  decide

end Collatz

end TuningLean
