import Mathlib
import TuningLean.CollatzAnyInterval

/-!
# Circles of two notes: the convergents of √2

`CollatzAnyInterval.lean` shows that the evenly spaced circle of an interval closes exactly
when the two sides of its comma differ by one. This file finds every such circle of two
notes.

A circle of two notes divides the octave in half, so its interval is counted as a tritone.
With the interval `P/Q`, the two sides of the comma are `2 Q^2` and `P^2`, and they differ
by one exactly when `P^2 + 1 = 2 Q^2` or `P^2 = 2 Q^2 + 1`. The solutions are

  `1/1, 3/2, 7/5, 17/12, 41/29, 99/70, ...`

each got from the last by `P' = P + 2 Q`, `Q' = P + Q` (`sqrtTwoConv`). These are the
convergents of the continued fraction of `√2`. That name is the classical one and is not
proved here: what is proved is the rule above, the equation each satisfies
(`sqrtTwoConv_pell`), and that there are no other solutions (`exists_sqrtTwoConv`).

**The result.**

* `sqrtTwoConv_links`, `sqrtTwoConv_linksOver`: the circle of each one closes on the two
  numbers of the next. From the member `Q'`, one tritone `P/Q` tempered by one beat reaches
  `P'`, and a second, lowered an octave, returns to `Q'`. The beats are wide for
  `1/1, 7/5, 41/29, ...` and narrow for `3/2, 17/12, 99/70, ...`.
* `twoNotes_closesI_iff_conv`, `twoNotes_closesOverI_iff_conv`: these are the only evenly
  spaced circles of two notes that close.

The second of them, `3/2`, is the 5th counted as half an octave, and its circle is the
cycle `5, 7` of `3n - 1`: a 5th down and a 4th up (`wholeTones_conv`). So that cycle is the
first of a family that never ends. Then `7/5` closes on `12, 17`, and `17/12` on `29, 41`.

The denominator `Q` may be even. Its factors of 2 belong to the octaves, so the circle of
`CollatzAnyInterval.lean` is that of `P/q` with `Q = 2^a q`, over `2 a + 1` octaves.
-/

namespace TuningLean

namespace Collatz

/-! ## Two notes -/

/-- The sum of the notes of an evenly spaced circle of two links. -/
theorem evenSumI_two (p q m : ℕ) : evenSumI p q 2 m 0 = p + q * 2 ^ (m / 2) := by
  simp [evenSumI, Finset.sum_range_succ]

private theorem coprime_two_odd (a : ℕ) : Nat.Coprime 2 (2 * a + 1) :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)

private theorem half_odd (a : ℕ) : (2 * a + 1) / 2 = a := by omega

private theorem two_pow_odd (a q : ℕ) : 2 ^ (2 * a + 1) * q ^ 2 = 2 * (2 ^ a * q) ^ 2 := by
  ring

/-- **Two notes, wide.** The evenly spaced circle of two links of `p/q` over `2 a + 1`
octaves closes exactly when `p^2 + 1 = 2 Q^2`, with `Q = 2^a q`, and then on `p + Q`. -/
theorem twoNotes_closesI_iff {p q a n : ℕ} (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    ClosesI p q 2 (evenLinks 2 (2 * a + 1)) n ↔
      p ^ 2 + 1 = 2 * (2 ^ a * q) ^ 2 ∧ n = p + 2 ^ a * q := by
  rw [evenLinks_closesI_iff (by norm_num) (by omega) (coprime_two_odd a) hp hpq,
    evenSumI_two, half_odd, two_pow_odd, mul_comm q]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

/-- **Two notes, narrow.** The evenly spaced circle of two links of `p/q` over `2 a + 1`
octaves closes over exactly when `p^2 = 2 Q^2 + 1`, with `Q = 2^a q`, and then on
`p + Q`. -/
theorem twoNotes_closesOverI_iff {p q a n : ℕ} (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q) :
    ClosesOverI p q 2 (evenLinks 2 (2 * a + 1)) n ↔
      p ^ 2 = 2 * (2 ^ a * q) ^ 2 + 1 ∧ n = p + 2 ^ a * q := by
  rw [evenLinks_closesOverI_iff (by norm_num) (by omega) (coprime_two_odd a) hp hpq,
    evenSumI_two, half_odd, two_pow_odd, mul_comm q]

/-! ## The convergents of √2 -/

/-- The convergents of `√2` as (numerator, denominator): `1/1, 3/2, 7/5, 17/12, ...`. -/
def sqrtTwoConv : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((sqrtTwoConv n).1 + 2 * (sqrtTwoConv n).2, (sqrtTwoConv n).1 + (sqrtTwoConv n).2)

theorem sqrtTwoConv_succ_fst (n : ℕ) :
    (sqrtTwoConv (n + 1)).1 = (sqrtTwoConv n).1 + 2 * (sqrtTwoConv n).2 := rfl

theorem sqrtTwoConv_succ_snd (n : ℕ) :
    (sqrtTwoConv (n + 1)).2 = (sqrtTwoConv n).1 + (sqrtTwoConv n).2 := rfl

/-- **The two sides of the comma differ by one**, the octaves above for an even index and
the intervals above for an odd one. -/
theorem sqrtTwoConv_pell (n : ℕ) :
    (Even n → (sqrtTwoConv n).1 ^ 2 + 1 = 2 * (sqrtTwoConv n).2 ^ 2) ∧
      (Odd n → (sqrtTwoConv n).1 ^ 2 = 2 * (sqrtTwoConv n).2 ^ 2 + 1) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  | succ n ih =>
    rw [sqrtTwoConv_succ_fst, sqrtTwoConv_succ_snd]
    constructor
    · intro h
      have hn : Odd n := by
        rcases Nat.even_or_odd n with he | ho
        · exact absurd h (Nat.not_even_iff_odd.mpr he.add_one)
        · exact ho
      have h1 := ih.2 hn
      nlinarith [h1]
    · intro h
      have hn : Even n := by
        rcases Nat.even_or_odd n with he | ho
        · exact he
        · exact absurd h (Nat.not_odd_iff_even.mpr ho.add_one)
      have h1 := ih.1 hn
      nlinarith [h1]

/-- **Wide: the circle of an even convergent closes on the next.** From `Q'`, the tritone
`P/Q` one beat wide reaches `P'`: `Q P' = P Q' + 1`. A second, lowered an octave, returns to
`Q'`: `2 Q Q' = P P' + 1`. -/
theorem sqrtTwoConv_links {n : ℕ} (hn : Even n) :
    (sqrtTwoConv n).2 * (sqrtTwoConv (n + 1)).1 =
        (sqrtTwoConv n).1 * (sqrtTwoConv (n + 1)).2 + 1 ∧
      2 * (sqrtTwoConv n).2 * (sqrtTwoConv (n + 1)).2 =
        (sqrtTwoConv n).1 * (sqrtTwoConv (n + 1)).1 + 1 := by
  have h := (sqrtTwoConv_pell n).1 hn
  rw [sqrtTwoConv_succ_fst, sqrtTwoConv_succ_snd]
  constructor <;> nlinarith [h]

/-- **Narrow: the circle of an odd convergent closes over on the next.** From `Q'`, the
tritone `P/Q` one beat narrow reaches `P'`: `Q P' + 1 = P Q'`. A second, lowered an octave,
returns to `Q'`: `2 Q Q' + 1 = P P'`. -/
theorem sqrtTwoConv_linksOver {n : ℕ} (hn : Odd n) :
    (sqrtTwoConv n).2 * (sqrtTwoConv (n + 1)).1 + 1 =
        (sqrtTwoConv n).1 * (sqrtTwoConv (n + 1)).2 ∧
      2 * (sqrtTwoConv n).2 * (sqrtTwoConv (n + 1)).2 + 1 =
        (sqrtTwoConv n).1 * (sqrtTwoConv (n + 1)).1 := by
  have h := (sqrtTwoConv_pell n).2 hn
  rw [sqrtTwoConv_succ_fst, sqrtTwoConv_succ_snd]
  constructor <;> nlinarith [h]

/-- The same as a circle that closes: with `Q = 2^a q`, the circle of two links of `P/q`
over `2 a + 1` octaves closes on `Q'`. -/
theorem sqrtTwoConv_closes {n a q : ℕ} (hn : Even n) (hQ : (sqrtTwoConv n).2 = 2 ^ a * q) :
    ClosesI (sqrtTwoConv n).1 q 2 (evenLinks 2 (2 * a + 1)) (sqrtTwoConv (n + 1)).2 := by
  have h := (sqrtTwoConv_pell n).1 hn
  rw [hQ] at h
  unfold ClosesI
  rw [lift_evenLinks, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), noteSumI_evenLinks,
    evenSumI_two, half_odd, two_pow_odd, sqrtTwoConv_succ_snd, hQ, ← h]
  ring

/-- The same as a circle that closes over. -/
theorem sqrtTwoConv_closesOver {n a q : ℕ} (hn : Odd n)
    (hQ : (sqrtTwoConv n).2 = 2 ^ a * q) :
    ClosesOverI (sqrtTwoConv n).1 q 2 (evenLinks 2 (2 * a + 1)) (sqrtTwoConv (n + 1)).2 := by
  have h := (sqrtTwoConv_pell n).2 hn
  rw [hQ] at h
  unfold ClosesOverI
  rw [lift_evenLinks, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), noteSumI_evenLinks,
    evenSumI_two, half_odd, two_pow_odd, sqrtTwoConv_succ_snd, hQ, h]
  ring

/-! ## There are no others -/

/-- **Every solution is a convergent.** If `P^2` and `2 Q^2` differ by one, with `Q` at
least 1, then `P/Q` is one of the sequence. -/
theorem exists_sqrtTwoConv {P Q : ℕ} (hQ : 0 < Q)
    (h : P ^ 2 + 1 = 2 * Q ^ 2 ∨ P ^ 2 = 2 * Q ^ 2 + 1) : ∃ n, sqrtTwoConv n = (P, Q) := by
  induction Q using Nat.strong_induction_on generalizing P with
  | _ Q ih =>
    rcases Nat.lt_or_ge Q 2 with hQ2 | hQ2
    · have hQ1 : Q = 1 := by omega
      subst hQ1
      have hP1 : P ≤ 1 := by
        by_contra hc
        have h2 : 2 ≤ P := by omega
        have h4 : 4 ≤ P ^ 2 := by nlinarith
        rcases h with h | h <;> omega
      have hP0 : P ≠ 0 := by
        rintro rfl
        rcases h with h | h <;> norm_num at h
      have hP : P = 1 := by omega
      subst hP
      exact ⟨0, rfl⟩
    · have h4 : 4 ≤ Q ^ 2 := by nlinarith
      have hPQ : Q < P := by
        by_contra hc
        have h1 : P ≤ Q := by omega
        have h2 : P ^ 2 ≤ Q ^ 2 := by nlinarith
        rcases h with h | h <;> omega
      have hP2Q : P < 2 * Q := by
        by_contra hc
        have h1 : 2 * Q ≤ P := by omega
        have h2 : 4 * Q ^ 2 ≤ P ^ 2 := by nlinarith
        rcases h with h | h <;> omega
      obtain ⟨Q₀, rfl⟩ : ∃ Q₀, P = Q + Q₀ := ⟨P - Q, by omega⟩
      obtain ⟨P₀, rfl⟩ : ∃ P₀, Q = P₀ + Q₀ := ⟨Q - Q₀, by omega⟩
      have hnew : P₀ ^ 2 + 1 = 2 * Q₀ ^ 2 ∨ P₀ ^ 2 = 2 * Q₀ ^ 2 + 1 := by
        rcases h with h | h
        · right
          nlinarith [h]
        · left
          nlinarith [h]
      obtain ⟨n, hn⟩ := ih Q₀ (by omega) (by omega) hnew
      have e1 : (sqrtTwoConv (n + 1)).1 = P₀ + Q₀ + Q₀ := by
        rw [sqrtTwoConv_succ_fst, hn]
        change P₀ + 2 * Q₀ = P₀ + Q₀ + Q₀
        omega
      have e2 : (sqrtTwoConv (n + 1)).2 = P₀ + Q₀ := by
        rw [sqrtTwoConv_succ_snd, hn]
      exact ⟨n + 1, Prod.ext e1 e2⟩

/-- **The evenly spaced circles of two notes that close are the even convergents of √2**,
each on the denominator of the next. -/
theorem twoNotes_closesI_iff_conv {p q a n : ℕ} (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (hq : 0 < q) :
    ClosesI p q 2 (evenLinks 2 (2 * a + 1)) n ↔
      ∃ i, Even i ∧ sqrtTwoConv i = (p, 2 ^ a * q) ∧ n = (sqrtTwoConv (i + 1)).2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (twoNotes_closesI_iff hp hpq).mp h
    have hQ : 0 < 2 ^ a * q := Nat.mul_pos (by positivity) hq
    obtain ⟨i, hi⟩ := exists_sqrtTwoConv hQ (Or.inl h1)
    refine ⟨i, ?_, hi, ?_⟩
    · rcases Nat.even_or_odd i with he | ho
      · exact he
      · have h3 := (sqrtTwoConv_pell i).2 ho
        rw [hi] at h3
        have h4 : p ^ 2 = 2 * (2 ^ a * q) ^ 2 + 1 := h3
        omega
    · rw [sqrtTwoConv_succ_snd, hi]
      exact h2
  · rintro ⟨i, he, hi, rfl⟩
    have hp' : (sqrtTwoConv i).1 = p := by rw [hi]
    have hQ : (sqrtTwoConv i).2 = 2 ^ a * q := by rw [hi]
    have h := sqrtTwoConv_closes he hQ
    rwa [hp'] at h

/-- **The evenly spaced circles of two notes that close over are the odd convergents of
√2**, each on the denominator of the next. -/
theorem twoNotes_closesOverI_iff_conv {p q a n : ℕ} (hp : ¬ 2 ∣ p) (hpq : Nat.Coprime p q)
    (hq : 0 < q) :
    ClosesOverI p q 2 (evenLinks 2 (2 * a + 1)) n ↔
      ∃ i, Odd i ∧ sqrtTwoConv i = (p, 2 ^ a * q) ∧ n = (sqrtTwoConv (i + 1)).2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (twoNotes_closesOverI_iff hp hpq).mp h
    have hQ : 0 < 2 ^ a * q := Nat.mul_pos (by positivity) hq
    obtain ⟨i, hi⟩ := exists_sqrtTwoConv hQ (Or.inr h1)
    refine ⟨i, ?_, hi, ?_⟩
    · rcases Nat.even_or_odd i with he | ho
      · have h3 := (sqrtTwoConv_pell i).1 he
        rw [hi] at h3
        have h4 : p ^ 2 + 1 = 2 * (2 ^ a * q) ^ 2 := h3
        omega
      · exact ho
    · rw [sqrtTwoConv_succ_snd, hi]
      exact h2
  · rintro ⟨i, ho, hi, rfl⟩
    have hp' : (sqrtTwoConv i).1 = p := by rw [hi]
    have hQ : (sqrtTwoConv i).2 = 2 ^ a * q := by rw [hi]
    have h := sqrtTwoConv_closesOver ho hQ
    rwa [hp'] at h

/-! ## The first of them -/

/-- The first six: `1/1, 3/2, 7/5, 17/12, 41/29, 99/70`. -/
theorem sqrtTwoConv_first :
    sqrtTwoConv 0 = (1, 1) ∧ sqrtTwoConv 1 = (3, 2) ∧ sqrtTwoConv 2 = (7, 5) ∧
      sqrtTwoConv 3 = (17, 12) ∧ sqrtTwoConv 4 = (41, 29) ∧ sqrtTwoConv 5 = (99, 70) := by
  decide

/-- **The cycle `5, 7` of `3n - 1` is the circle of the convergent `3/2`.** It closes over
on 5, the denominator of the next convergent `7/5`. -/
theorem wholeTones_conv : ClosesOver 2 (evenLinks 2 3) 5 := by
  have h := sqrtTwoConv_closesOver (n := 1) (a := 1) (q := 1) (by decide) (by decide)
  exact closesOverI_three_one.mp h

end Collatz

end TuningLean
