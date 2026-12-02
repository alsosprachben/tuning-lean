import Mathlib
import TuningLean.Coverage
import TuningLean.CollatzAnyInterval

/-!
# Circle coverage: the common factor of the sum and the difference

For a circle of `K` links over `M` octaves, the links and the octaves are the two counts of
the circle. After `i` links the octaves and the note are the quotient and the remainder of
`i M` by `K` (`lift_evenLinks_add_note`). When the counts have no common factor, the circle
reaches every one of its `K` notes once. When they share a factor `g`, it reaches only
`K / g` notes and goes round them `g` times. That is the circle coverage of the article,
proved in `Coverage.lean` (`Coverage.coverage`, `Coverage.covers_iff_coprime`,
`Coverage.note_add_period`). This file shows that the same `g` governs the arithmetic of
closing.

Write `K = g k` and `M = g m` with `k` and `m` free of common factors. For the evenly spaced
circle of any interval `p/q`, with `p` odd and `p`, `q` free of common factors:

* `evenSumI_coprime` (in `CollatzAnyInterval.lean`): with `g = 1`, the sum of the notes and
  the difference between the two sides of the comma have no common factor.
* `evenSumI_gcd_beat`: in general, their greatest common factor, times the difference of the
  circle gone round once, is the difference of the whole circle. So the common factor is the
  whole difference divided by the difference of once round.
* `evenLinks_closesI_all`, `evenLinks_closesOverI_all`: so a circle of any size closes
  exactly when the two sides of the comma of once round differ by one, and then on the sum
  of the notes of once round. `evenLinks_closesI_gcd` and `evenLinks_closesOverI_gcd` say
  the same for any `K` and `M`, with `g` their greatest common factor.

**Round `d` times.** `rounds A B d` is `A^(d-1) + A^(d-2) B + ... + B^(d-1)`, where `A` and
`B` are the two sides of the comma of once round. It is the factor by which both the sum of
the notes (`noteSumI_rounds`) and the difference (`rounds_mul_sub`) grow when a circle goes
round `d` times. `ClosesI.of_period` and `ClosesI.period` use it to pass between a circle
gone round several times and the circle gone round once, for any interval and any links
that repeat. `noteSumI_add` is the rule for two circles joined.
-/

namespace TuningLean

namespace Collatz

/-! ## The two counts -/

/-- **The octaves and the note of the evenly spaced circle are the quotient and the
remainder of one division**: after `i` links, `k (octaves) + (note) = i m`. -/
theorem lift_evenLinks_add_note (k m i : ℕ) :
    k * lift (evenLinks k m) i + Coverage.note k m i = i * m := by
  rw [lift_evenLinks]
  exact Nat.div_add_mod (i * m) k

/-! ## Two circles joined -/

/-- **The notes of two circles joined**, for any interval. A circle of `j` links followed
by a circle of `d` links: the first circle's notes are multiplied by `p^d`, and the second
circle's notes by `q^j` and the octaves of the first. -/
theorem noteSumI_add (p q : ℕ) (a : ℕ → ℕ) (j d : ℕ) :
    noteSumI p q a (j + d) =
      p ^ d * noteSumI p q a j +
        q ^ j * 2 ^ lift a j * noteSumI p q (fun i => a (j + i)) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, noteSumI_succ, ih, noteSumI_succ, lift_shift]
    ring

theorem noteSumI_pos {p : ℕ} (hp : 0 < p) (q : ℕ) (a : ℕ → ℕ) {k : ℕ} (hk : 0 < k) :
    0 < noteSumI p q a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [noteSumI_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp
    · have := Nat.mul_pos hp (ih hk')
      omega

/-! ## Round `d` times -/

/-- The factor by which a circle grows when it goes round `d` times: with `A` and `B` the
two sides of the comma of once round, `A^(d-1) + A^(d-2) B + ... + B^(d-1)`. -/
def rounds (A B : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => B * rounds A B d + A ^ d

@[simp] theorem rounds_zero (A B : ℕ) : rounds A B 0 = 0 := rfl

theorem rounds_succ (A B d : ℕ) : rounds A B (d + 1) = B * rounds A B d + A ^ d := rfl

@[simp] theorem rounds_one (A B : ℕ) : rounds A B 1 = 1 := by simp [rounds_succ]

theorem rounds_pos {B : ℕ} (hB : 0 < B) (A : ℕ) {d : ℕ} (hd : 0 < d) : 0 < rounds A B d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [rounds_succ]
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · simp
    · have := Nat.mul_pos hB (ih hd')
      omega

/-- **The difference grows by `rounds`**: `(A - B) (rounds A B d) = A^d - B^d`. -/
theorem rounds_mul_sub (A B d : ℕ) :
    ((A : ℤ) - B) * rounds A B d = (A : ℤ) ^ d - (B : ℤ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [rounds_succ]
    push_cast
    linear_combination (B : ℤ) * ih

private theorem period_mul' {k : ℕ} {a : ℕ → ℕ} (hp : ∀ i, a (k + i) = a i) :
    ∀ d i, a (d * k + i) = a i := by
  intro d
  induction d with
  | zero => intro i; simp
  | succ d ih =>
    intro i
    rw [show (d + 1) * k + i = k + (d * k + i) by ring, hp, ih]

/-- **The sum of the notes grows by `rounds`.** Round `d` times, the notes are those of once
round times `rounds A B d`, with `A = 2^m q^k` and `B = p^k`. -/
theorem noteSumI_rounds (p q : ℕ) {k : ℕ} {a : ℕ → ℕ} (hp : ∀ i, a (k + i) = a i) (d : ℕ) :
    noteSumI p q a (d * k) =
      rounds (2 ^ lift a k * q ^ k) (p ^ k) d * noteSumI p q a k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show (d + 1) * k = d * k + k by ring, noteSumI_add, lift_period hp,
      funext (period_mul' hp d), ih, rounds_succ]
    ring

/-! ## A circle gone round several times closes exactly when once round does -/

/-- **A circle of any interval that closes when gone round several times closes when gone
round once.** -/
theorem ClosesI.of_period {p q k d : ℕ} {a : ℕ → ℕ} {n : ℕ} (hp0 : 0 < p) (hd : 0 < d)
    (hp : ∀ i, a (k + i) = a i) (h : ClosesI p q (d * k) a n) : ClosesI p q k a n := by
  unfold ClosesI at h ⊢
  rw [lift_period hp, noteSumI_rounds p q hp d] at h
  have hR : 0 < rounds (2 ^ lift a k * q ^ k) (p ^ k) d := rounds_pos (pow_pos hp0 k) _ hd
  have hid := rounds_mul_sub (2 ^ lift a k * q ^ k) (p ^ k) d
  push_cast at hid
  generalize rounds (2 ^ lift a k * q ^ k) (p ^ k) d = R at h hR hid
  have h' : (2 ^ lift a k * q ^ k) ^ d * n = (p ^ k) ^ d * n + R * noteSumI p q a k := by
    rw [show (2 ^ lift a k * q ^ k) ^ d = 2 ^ (d * lift a k) * q ^ (d * k) by ring,
      show (p ^ k) ^ d = p ^ (d * k) by ring]
    exact h
  have hZ : ((2 : ℤ) ^ lift a k * (q : ℤ) ^ k) ^ d * n =
      ((p : ℤ) ^ k) ^ d * n + R * noteSumI p q a k := by exact_mod_cast h'
  have key : (R : ℤ) *
      (((2 : ℤ) ^ lift a k * (q : ℤ) ^ k - (p : ℤ) ^ k) * n - noteSumI p q a k) = 0 := by
    linear_combination hZ + (n : ℤ) * hid
  have hR' : (R : ℤ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 := (mul_eq_zero.mp key).resolve_left hR'
  have h2 : (2 : ℤ) ^ lift a k * (q : ℤ) ^ k * n = (p : ℤ) ^ k * n + noteSumI p q a k := by
    linear_combination h1
  exact_mod_cast h2

/-- **A circle of any interval that closes over when gone round several times closes over
when gone round once.** -/
theorem ClosesOverI.of_period {p q k d : ℕ} {a : ℕ → ℕ} {n : ℕ} (hp0 : 0 < p) (hd : 0 < d)
    (hp : ∀ i, a (k + i) = a i) (h : ClosesOverI p q (d * k) a n) : ClosesOverI p q k a n := by
  unfold ClosesOverI at h ⊢
  rw [lift_period hp, noteSumI_rounds p q hp d] at h
  have hR : 0 < rounds (2 ^ lift a k * q ^ k) (p ^ k) d := rounds_pos (pow_pos hp0 k) _ hd
  have hid := rounds_mul_sub (2 ^ lift a k * q ^ k) (p ^ k) d
  push_cast at hid
  generalize rounds (2 ^ lift a k * q ^ k) (p ^ k) d = R at h hR hid
  have h' : (p ^ k) ^ d * n = (2 ^ lift a k * q ^ k) ^ d * n + R * noteSumI p q a k := by
    rw [show (2 ^ lift a k * q ^ k) ^ d = 2 ^ (d * lift a k) * q ^ (d * k) by ring,
      show (p ^ k) ^ d = p ^ (d * k) by ring]
    exact h
  have hZ : ((p : ℤ) ^ k) ^ d * n =
      ((2 : ℤ) ^ lift a k * (q : ℤ) ^ k) ^ d * n + R * noteSumI p q a k := by
    exact_mod_cast h'
  have key : (R : ℤ) *
      (((p : ℤ) ^ k - (2 : ℤ) ^ lift a k * (q : ℤ) ^ k) * n - noteSumI p q a k) = 0 := by
    linear_combination hZ - (n : ℤ) * hid
  have hR' : (R : ℤ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 := (mul_eq_zero.mp key).resolve_left hR'
  have h2 : (p : ℤ) ^ k * n = (2 : ℤ) ^ lift a k * (q : ℤ) ^ k * n + noteSumI p q a k := by
    linear_combination h1
  exact_mod_cast h2

/-- **A circle of any interval that closes still closes, on the same number, when gone
round several times.** -/
theorem ClosesI.period {p q k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hp : ∀ i, a (k + i) = a i) (d : ℕ)
    (h : ClosesI p q k a n) : ClosesI p q (d * k) a n := by
  unfold ClosesI at h ⊢
  rw [lift_period hp, noteSumI_rounds p q hp d]
  have hid := rounds_mul_sub (2 ^ lift a k * q ^ k) (p ^ k) d
  push_cast at hid
  generalize rounds (2 ^ lift a k * q ^ k) (p ^ k) d = R at hid ⊢
  have hZ1 : (2 : ℤ) ^ lift a k * (q : ℤ) ^ k * n = (p : ℤ) ^ k * n + noteSumI p q a k := by
    exact_mod_cast h
  have hZ : ((2 : ℤ) ^ lift a k * (q : ℤ) ^ k) ^ d * n =
      ((p : ℤ) ^ k) ^ d * n + R * noteSumI p q a k := by
    linear_combination (R : ℤ) * hZ1 - (n : ℤ) * hid
  have h' : (2 ^ lift a k * q ^ k) ^ d * n = (p ^ k) ^ d * n + R * noteSumI p q a k := by
    exact_mod_cast hZ
  rw [show (2 ^ lift a k * q ^ k) ^ d = 2 ^ (d * lift a k) * q ^ (d * k) by ring,
    show (p ^ k) ^ d = p ^ (d * k) by ring] at h'
  exact h'

/-- **A circle of any interval that closes over still closes over, on the same number, when
gone round several times.** -/
theorem ClosesOverI.period {p q k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hp : ∀ i, a (k + i) = a i)
    (d : ℕ) (h : ClosesOverI p q k a n) : ClosesOverI p q (d * k) a n := by
  unfold ClosesOverI at h ⊢
  rw [lift_period hp, noteSumI_rounds p q hp d]
  have hid := rounds_mul_sub (2 ^ lift a k * q ^ k) (p ^ k) d
  push_cast at hid
  generalize rounds (2 ^ lift a k * q ^ k) (p ^ k) d = R at hid ⊢
  have hZ1 : (p : ℤ) ^ k * n = (2 : ℤ) ^ lift a k * (q : ℤ) ^ k * n + noteSumI p q a k := by
    exact_mod_cast h
  have hZ : ((p : ℤ) ^ k) ^ d * n =
      ((2 : ℤ) ^ lift a k * (q : ℤ) ^ k) ^ d * n + R * noteSumI p q a k := by
    linear_combination (R : ℤ) * hZ1 + (n : ℤ) * hid
  have h' : (p ^ k) ^ d * n = (2 ^ lift a k * q ^ k) ^ d * n + R * noteSumI p q a k := by
    exact_mod_cast hZ
  rw [show (2 ^ lift a k * q ^ k) ^ d = 2 ^ (d * lift a k) * q ^ (d * k) by ring,
    show (p ^ k) ^ d = p ^ (d * k) by ring] at h'
  exact h'

/-! ## The common factor of the sum and the difference -/

/-- Round `g` times, the sum of the notes of the evenly spaced circle is that of once round
times `rounds`. -/
theorem evenSumI_mul_left (p q : ℕ) {g k : ℕ} (hg : 0 < g) (hk : 0 < k) (m : ℕ) :
    evenSumI p q (g * k) (g * m) 0 =
      rounds (2 ^ m * q ^ k) (p ^ k) g * evenSumI p q k m 0 := by
  have h := noteSumI_rounds p q (evenLinks_period hk m) g
  rw [lift_evenLinks, Nat.mul_div_cancel_left m hk, noteSumI_evenLinks] at h
  rw [← noteSumI_evenLinks, evenLinks_mul_left hg]
  exact h

/-- **The common factor is `rounds`.** With `c` the difference between the two sides of the
comma of once round, the whole circle has the difference `c (rounds A B g)`, and its
greatest common factor with the sum of the notes is `rounds A B g`. -/
theorem evenSumI_gcd {p q k m c : ℕ} (g : ℕ) (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (hB : 2 ^ m * q ^ k = p ^ k + c ∨ p ^ k = 2 ^ m * q ^ k + c) :
    Nat.gcd (evenSumI p q (g * k) (g * m) 0) (c * rounds (2 ^ m * q ^ k) (p ^ k) g) =
      rounds (2 ^ m * q ^ k) (p ^ k) g := by
  rw [evenSumI_mul_left p q hg hk m, mul_comm c, Nat.gcd_mul_left,
    (evenSumI_coprime hk hm hkm hp hpq hB).gcd_eq_one, mul_one]

/-- **Circle coverage.** For the evenly spaced circle of `g k` links over `g m` octaves,
with `k` and `m` free of common factors: the greatest common factor of the sum of its notes
and the difference between the two sides of its comma, times the difference of once round,
is the difference of the whole circle. -/
theorem evenSumI_gcd_beat {p q k m : ℕ} (g : ℕ) (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    (Int.gcd (evenSumI p q (g * k) (g * m) 0)
        ((2 : ℤ) ^ (g * m) * (q : ℤ) ^ (g * k) - (p : ℤ) ^ (g * k)) : ℤ) *
        ((2 : ℤ) ^ m * (q : ℤ) ^ k - (p : ℤ) ^ k) =
      (2 : ℤ) ^ (g * m) * (q : ℤ) ^ (g * k) - (p : ℤ) ^ (g * k) := by
  have hid := rounds_mul_sub (2 ^ m * q ^ k) (p ^ k) g
  push_cast at hid
  have hD : (2 : ℤ) ^ (g * m) * (q : ℤ) ^ (g * k) - (p : ℤ) ^ (g * k) =
      ((2 : ℤ) ^ m * (q : ℤ) ^ k) ^ g - ((p : ℤ) ^ k) ^ g := by ring
  rw [hD, ← hid]
  have hgcd : Int.gcd (evenSumI p q (g * k) (g * m) 0 : ℤ)
      (((2 : ℤ) ^ m * (q : ℤ) ^ k - (p : ℤ) ^ k) *
        (rounds (2 ^ m * q ^ k) (p ^ k) g : ℤ)) = rounds (2 ^ m * q ^ k) (p ^ k) g := by
    rcases le_total (p ^ k) (2 ^ m * q ^ k) with hle | hle
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
      have hcZ : (2 : ℤ) ^ m * (q : ℤ) ^ k - (p : ℤ) ^ k = (c : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hc
        push_cast at this
        linarith
      rw [hcZ, ← Nat.cast_mul, Int.gcd_natCast_natCast]
      exact evenSumI_gcd g hg hk hm hkm hp hpq (Or.inl hc)
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
      have hcZ : (2 : ℤ) ^ m * (q : ℤ) ^ k - (p : ℤ) ^ k = -(c : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hc
        push_cast at this
        linarith
      rw [hcZ, neg_mul, Int.gcd_neg, ← Nat.cast_mul, Int.gcd_natCast_natCast]
      exact evenSumI_gcd g hg hk hm hkm hp hpq (Or.inr hc)
  rw [hgcd]
  ring

/-! ## Circles of any size -/

/-- **Any size, wide.** The evenly spaced circle of `g k` links over `g m` octaves closes
exactly when the two sides of the comma of once round differ by one, and then on the sum of
the notes of once round. -/
theorem evenLinks_closesI_all {p q k m g n : ℕ} (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    ClosesI p q (g * k) (evenLinks (g * k) (g * m)) n ↔
      2 ^ m * q ^ k = p ^ k + 1 ∧ n = evenSumI p q k m 0 := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact hp (dvd_zero 2))
  rw [evenLinks_mul_left hg, ← evenLinks_closesI_iff hk hm hkm hp hpq]
  exact ⟨ClosesI.of_period hp0 hg (evenLinks_period hk m),
    ClosesI.period (evenLinks_period hk m) g⟩

/-- **Any size, narrow.** The evenly spaced circle of `g k` links over `g m` octaves closes
over exactly when the two sides of the comma of once round differ by one, and then on the
sum of the notes of once round. -/
theorem evenLinks_closesOverI_all {p q k m g n : ℕ} (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (hkm : Nat.Coprime k m) (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    ClosesOverI p q (g * k) (evenLinks (g * k) (g * m)) n ↔
      p ^ k = 2 ^ m * q ^ k + 1 ∧ n = evenSumI p q k m 0 := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact hp (dvd_zero 2))
  rw [evenLinks_mul_left hg, ← evenLinks_closesOverI_iff hk hm hkm hp hpq]
  exact ⟨ClosesOverI.of_period hp0 hg (evenLinks_period hk m),
    ClosesOverI.period (evenLinks_period hk m) g⟩

/-- **Any links and octaves, wide.** With `g` the greatest common factor of the links `K`
and the octaves `M`, the evenly spaced circle closes exactly when the two sides of the
comma of the circle of `K / g` links over `M / g` octaves differ by one. -/
theorem evenLinks_closesI_gcd {p q K M n : ℕ} (hK : 0 < K) (hM : 0 < M) (hp : ¬ 2 ∣ p)
    (hpq : Nat.Coprime p q) :
    ClosesI p q K (evenLinks K M) n ↔
      2 ^ (M / Nat.gcd K M) * q ^ (K / Nat.gcd K M) = p ^ (K / Nat.gcd K M) + 1 ∧
        n = evenSumI p q (K / Nat.gcd K M) (M / Nat.gcd K M) 0 := by
  have hg : 0 < Nat.gcd K M := Nat.gcd_pos_of_pos_left M hK
  have hK' : Nat.gcd K M * (K / Nat.gcd K M) = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K M)
  have hM' : Nat.gcd K M * (M / Nat.gcd K M) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right K M)
  have hk : 0 < K / Nat.gcd K M := Nat.div_pos (Nat.gcd_le_left M hK) hg
  have hm : 0 < M / Nat.gcd K M := Nat.div_pos (Nat.gcd_le_right K hM) hg
  have h := evenLinks_closesI_all (n := n) hg hk hm (Nat.coprime_div_gcd_div_gcd hg) hp hpq
  rw [hK', hM'] at h
  exact h

/-- **Any links and octaves, narrow.** -/
theorem evenLinks_closesOverI_gcd {p q K M n : ℕ} (hK : 0 < K) (hM : 0 < M) (hp : ¬ 2 ∣ p)
    (hpq : Nat.Coprime p q) :
    ClosesOverI p q K (evenLinks K M) n ↔
      p ^ (K / Nat.gcd K M) = 2 ^ (M / Nat.gcd K M) * q ^ (K / Nat.gcd K M) + 1 ∧
        n = evenSumI p q (K / Nat.gcd K M) (M / Nat.gcd K M) 0 := by
  have hg : 0 < Nat.gcd K M := Nat.gcd_pos_of_pos_left M hK
  have hK' : Nat.gcd K M * (K / Nat.gcd K M) = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K M)
  have hM' : Nat.gcd K M * (M / Nat.gcd K M) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right K M)
  have hk : 0 < K / Nat.gcd K M := Nat.div_pos (Nat.gcd_le_left M hK) hg
  have hm : 0 < M / Nat.gcd K M := Nat.div_pos (Nat.gcd_le_right K hM) hg
  have h := evenLinks_closesOverI_all (n := n) hg hk hm (Nat.coprime_div_gcd_div_gcd hg) hp hpq
  rw [hK', hM'] at h
  exact h

/-! ## Examples -/

/-- The circle of 5ths of `3n - 1` gone round twice: two links over two octaves. The sum of
its notes is `3 + 2 = 5`, the difference is `9 - 4 = 5`, and their common factor is 5: the
whole difference, because the difference of once round is `3 - 2 = 1`. -/
theorem coverage_example :
    evenSumI 3 1 2 2 0 = 5 ∧ 3 ^ 2 = 2 ^ 2 * 1 ^ 2 + 5 ∧ rounds (2 ^ 1 * 1 ^ 1) (3 ^ 1) 2 = 5 := by
  decide

end Collatz

end TuningLean
