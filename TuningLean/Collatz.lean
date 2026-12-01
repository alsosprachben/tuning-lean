import Mathlib
import TuningLean.HybridMean
import TuningLean.TwoStep

/-!
# The cycle half of the Collatz conjecture, as a statement about circles of 5ths

The Collatz step halves an even number and sends an odd `n` to `3n + 1`. The conjecture has
two halves: no orbit grows for ever, and `1, 4, 2` is the only cycle. This file states the
second half in the vocabulary of this project, and proves that the statement is equivalent
to the usual one. **The conjecture itself is not proved here**, and nothing in this file
bears on the first half. What is proved toward it is the known kind of bound: the circle
conjecture holds for circles of fewer than 971 links.

**The circle.** Take `k` links. Link `i` is the ratio `2^(a i) / 3` with `a i ≥ 1`: a pure
5th down for `a i = 1`, and that raised an octave for each further one, so `a i = 2` is a
4th up and `a i = 3` an 11th up. Starting on `3^(k-1)`, the notes are whole numbers (`note`,
`note_succ`), and after `k` links the circle is back on its start times the comma
`2^m / 3^k`, where `m = lift a k` is the total of the `a i`. The circle is `k` 5ths over
`m - k` octaves.

**The test.** The *beat number* of the circle is `2^m - 3^k`, the difference between the two
sides of its comma (`beat`). The circle *closes on `n`* when its notes add up to `n` times
its beat number (`Closes`, `closes_iff_beat`, `noteSum_eq_sum`).

**The conjecture** (`CircleConjecture`): the only circle that closes is the circle of 4ths.
That circle closes on 1 (`fourths_close`), and a circle of 4ths closes on nothing else
(`Closes.eq_one_of_fourths`).

**The equivalence** (`noOtherCycle_iff_circleConjecture`): `CircleConjecture` holds exactly
when `1, 2, 4` are the only numbers that the Collatz step ever brings back to themselves
(`NoOtherCycle`). This is the reformulation of Böhm and Sontacchi (1978).

**The same thing as a tempered circle.** A circle closes on `n` exactly when there are
whole numbers `x 0 = n, x 1, …, x k = n`, each got from the one before by going up a 12th,
adding one, and coming down `a i` octaves (`Chain`, `closes_iff_chain`). Adding one to `3x`
widens that 5th by `log₂(1 + 1/(3x))`, which is one beat against the third harmonic of `x`.

* `Chain.tempered`: the `k` 5ths, each wide by its one beat, add up to exactly `m - k`
  octaves. So a cycle is a circle of `k` tempered 5ths that closes, and `m - k` octaves less
  `k` pure 5ths is the comma its beats temper out.
* `Chain.comma_bounds`: so the pure 5ths must fall short of the octaves, and by no more
  than `k` times the widening of the lowest member.

**Which circles could close: comma space.** A cycle with no low member needs pure 5ths
that fall short of their octaves by very little, and the circles of comma space
(`TwoStep.lean`, `Records.lean`) are the records for that.

* `between_bracket`, `Chain.past_circle`: take a state of comma space, `m` 5ths just over
  `d` octaves and `m'` just under `d'`. If the `m'` 5ths still fall short when each is
  widened by one beat at `B` (a comparison of whole numbers, `widened_short`), a cycle
  with no member below `B` has at least `N = m + m'` links.
* `ChecksTo`, `Closes.fourths_or_long`, `circleConjectureBelow_of_checks`,
  `odd_cycle_long`: so if every start below `B` reaches 1, a circle that closes is the
  circle of 4ths or has at least `N` links.
* `checksTo_387`, `checksTo_27114`, `checksTo_99781`, `ChecksTo.extend`: every start below
  387, below 27114, and below 99781 reaches 1, checked by Lean's kernel, the last in ranges.
* `circleConjectureBelow_41`, `circleConjectureBelow_306`, `circleConjectureBelow_971`,
  `odd_cycle_ge_971`: so the circle conjecture holds for circles of fewer than 971 links,
  and a Collatz cycle other than `1, 4, 2` has at least 971 odd steps.
* `circleConjectureBelow_15601`: the same below 15601 links, on the hypothesis that every
  start below 80,497,517 reaches 1. That check is not made here.

These bounds are known in substance; the thresholds are where a circle of comma space on
the falling-short side comes next. They say where a cycle could be, not whether one exists.

**The other side of the comma.** Circles whose pure 5ths overshoot their octaves, and the
step `3n - 1` they belong to, are in `CollatzMirror.lean`.
-/

open Real Finset

namespace TuningLean

namespace Collatz

open HybridMean

/-! ## The usual statement -/

/-- The Collatz step: halve an even number, triple an odd one and add one. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- **The cycle half of the Collatz conjecture**, as usually stated: 1, 2 and 4 are the only
positive numbers that some number of steps brings back to themselves. -/
def NoOtherCycle : Prop :=
  ∀ n t : ℕ, 0 < n → 0 < t → step^[t] n = n → n = 1 ∨ n = 2 ∨ n = 4

/-! ## The circle -/

/-- The total of the first `i` links: the power of 2 in note `i`. -/
def lift (a : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, a j

/-- Note `i` of a circle of `k` links that starts on `3^(k-1)`. -/
def note (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := 3 ^ (k - 1 - i) * 2 ^ lift a i

/-- The sum of the notes of a circle of `k` links, by recursion on `k`: one more link
triples every note and adds a new last one. -/
def noteSum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * noteSum a k + 2 ^ lift a k

@[simp] theorem lift_zero (a : ℕ → ℕ) : lift a 0 = 0 := by simp [lift]

theorem lift_succ (a : ℕ → ℕ) (i : ℕ) : lift a (i + 1) = lift a i + a i := by
  simp [lift, sum_range_succ]

theorem lift_mono (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : lift a i ≤ lift a j :=
  sum_le_sum_of_subset (range_mono h)

/-- With every `a i` at least 1, the first `k` of them total at least `k`. -/
theorem le_lift {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, i < k → 1 ≤ a i) : k ≤ lift a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => ha i (by omega))
    have h2 := ha k (by omega)
    rw [lift_succ]
    omega

@[simp] theorem noteSum_zero (a : ℕ → ℕ) : noteSum a 0 = 0 := rfl

theorem noteSum_succ (a : ℕ → ℕ) (k : ℕ) :
    noteSum a (k + 1) = 3 * noteSum a k + 2 ^ lift a k := rfl

/-- **Each link is the ratio `2^(a i) / 3`**: the next note is the note before times it. For
`a i = 1` that is a pure 5th down, and each further one raises it an octave. -/
theorem note_succ {k : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i + 1 < k) :
    3 * note k a (i + 1) = 2 ^ a i * note k a i := by
  have e : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
  rw [note, note, e, lift_succ, pow_succ, pow_add]
  ring

/-- `noteSum` is the sum of the circle's notes. -/
theorem noteSum_eq_sum (a : ℕ → ℕ) (k : ℕ) : noteSum a k = ∑ i ∈ range k, note k a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, noteSum_succ, ih, mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i < k := mem_range.mp hi
      have e : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [note, note, e, pow_succ]
      ring
    · simp [note]

/-- The circle of `k` links `a` **closes on `n`**: its notes add up to `n` times its beat
number. Written without the subtraction, `2^m n = 3^k n + (the sum of the notes)`. -/
def Closes (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  2 ^ lift a k * n = 3 ^ k * n + noteSum a k

/-- The **beat number** of a circle: the difference between the two sides of its comma
`2^m / 3^k`. -/
def beat (k : ℕ) (a : ℕ → ℕ) : ℤ := 2 ^ lift a k - 3 ^ k

/-- A circle closes on `n` exactly when its notes add up to `n` times its beat number. -/
theorem closes_iff_beat {k : ℕ} {a : ℕ → ℕ} {n : ℕ} :
    Closes k a n ↔ beat k a * n = noteSum a k := by
  unfold Closes beat
  constructor
  · intro h
    have h' : (2 : ℤ) ^ lift a k * n = 3 ^ k * n + noteSum a k := by exact_mod_cast h
    linear_combination h'
  · intro h
    have h' : (2 : ℤ) ^ lift a k * n = 3 ^ k * n + noteSum a k := by linear_combination h
    exact_mod_cast h'

/-- **The conjecture, in our terms.** Among circles of `k ≥ 1` links, each a pure 5th down
or that raised by whole octaves (`a i ≥ 1`), the only one whose notes add up to a multiple
of its beat number is the circle of 4ths. -/
def CircleConjecture : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℕ) (n : ℕ), 0 < k → (∀ i, i < k → 1 ≤ a i) → Closes k a n →
    ∀ i, i < k → a i = 2

/-! ## The circle of 4ths -/

/-- In a circle of 4ths the notes and `3^k` add up to `4^k`. -/
theorem fourths {k : ℕ} {a : ℕ → ℕ} (h : ∀ i, i < k → a i = 2) :
    lift a k = 2 * k ∧ noteSum a k + 3 ^ k = 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have h4 : 2 ^ lift a k = 4 ^ k := by rw [h1, pow_mul]; norm_num
    refine ⟨by rw [lift_succ, h1, h k (by omega)]; ring, ?_⟩
    have e3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    have e4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [noteSum_succ, h4, e3, e4]
    omega

/-- **The circle of 4ths closes on 1**, whatever its length. This is the cycle `1, 4, 2`. -/
theorem fourths_close (k : ℕ) : Closes k (fun _ => 2) 1 := by
  obtain ⟨h1, h2⟩ := fourths (k := k) (a := fun _ => 2) (fun _ _ => rfl)
  have h4 : 2 ^ lift (fun _ => 2) k = 4 ^ k := by rw [h1, pow_mul]; norm_num
  unfold Closes
  rw [h4]
  omega

/-- A circle of 4ths closes on nothing but 1. -/
theorem Closes.eq_one_of_fourths {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hc : Closes k a n) (hk : 0 < k)
    (h : ∀ i, i < k → a i = 2) : n = 1 := by
  obtain ⟨h1, h2⟩ := fourths h
  have h4 : 2 ^ lift a k = 4 ^ k := by rw [h1, pow_mul]; norm_num
  unfold Closes at hc
  rw [h4] at hc
  have hlt : 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have key : (4 ^ k - 3 ^ k) * n = (4 ^ k - 3 ^ k) * 1 := by
    rw [Nat.sub_mul, mul_one]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) key

/-! ## The chain of members -/

/-- A chain of `k` odd steps: `x (j + 1)` is `x j` up a 12th, plus one, down `a j` octaves. -/
def Chain (k : ℕ) (a x : ℕ → ℕ) : Prop := ∀ j, j < k → 2 ^ a j * x (j + 1) = 3 * x j + 1

/-- Along a chain, member `j` raised by its octaves is `3^j` times the first member plus
the notes so far. -/
theorem Chain.reach {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) :
    ∀ j, j ≤ k → 2 ^ lift a j * x j = 3 ^ j * x 0 + noteSum a j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [lift_succ, pow_add, noteSum_succ]
    calc 2 ^ lift a j * 2 ^ a j * x (j + 1)
        = 2 ^ lift a j * (2 ^ a j * x (j + 1)) := by ring
      _ = 2 ^ lift a j * (3 * x j + 1) := by rw [h2]
      _ = 3 * (2 ^ lift a j * x j) + 2 ^ lift a j := by ring
      _ = 3 * (3 ^ j * x 0 + noteSum a j) + 2 ^ lift a j := by rw [h1]
      _ = 3 ^ (j + 1) * x 0 + (3 * noteSum a j + 2 ^ lift a j) := by ring

/-- A chain that returns to its first member is a circle that closes on it. -/
theorem Chain.closes {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : x k = x 0) :
    Closes k a (x 0) := by
  have h1 := h.reach k le_rfl
  rw [hk] at h1
  exact h1

theorem noteSum_split (a : ℕ → ℕ) (n j : ℕ) : ∀ d, ∃ T,
    3 ^ (j + d) * n + noteSum a (j + d) =
      3 ^ d * (3 ^ j * n + noteSum a j) + 2 ^ lift a j * T := by
  intro d
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (lift_mono a (Nat.le_add_right j d))
    refine ⟨3 * T + 2 ^ e, ?_⟩
    have e1 : noteSum a (j + (d + 1)) = 3 * noteSum a (j + d) + 2 ^ lift a j * 2 ^ e := by
      rw [← add_assoc, noteSum_succ, he, pow_add]
    calc 3 ^ (j + (d + 1)) * n + noteSum a (j + (d + 1))
        = 3 * (3 ^ (j + d) * n + noteSum a (j + d)) + 2 ^ lift a j * 2 ^ e := by
          rw [e1]; ring
      _ = 3 * (3 ^ d * (3 ^ j * n + noteSum a j) + 2 ^ lift a j * T) +
            2 ^ lift a j * 2 ^ e := by rw [hT]
      _ = 3 ^ (d + 1) * (3 ^ j * n + noteSum a j) + 2 ^ lift a j * (3 * T + 2 ^ e) := by ring

private theorem dvd_partial {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (h : Closes k a n) {j : ℕ}
    (hj : j ≤ k) : 2 ^ lift a j ∣ 3 ^ j * n + noteSum a j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨T, hT⟩ := noteSum_split a n j d
  have h1 : 2 ^ lift a j ∣ 2 ^ lift a (j + d) * n :=
    Dvd.dvd.mul_right (pow_dvd_pow 2 (lift_mono a (Nat.le_add_right j d))) n
  have h2 : 2 ^ lift a j ∣ 3 ^ d * (3 ^ j * n + noteSum a j) := by
    have e : 2 ^ lift a (j + d) * n =
        3 ^ d * (3 ^ j * n + noteSum a j) + 2 ^ lift a j * T := by
      rw [← hT]; exact h
    rw [e] at h1
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h1
  exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow _ _ (by norm_num)) h2

/-- A circle that closes on `n` has a chain of whole-number members from `n` back to `n`. -/
theorem Closes.chain {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (h : Closes k a n) :
    ∃ x : ℕ → ℕ, x 0 = n ∧ x k = n ∧ Chain k a x := by
  refine ⟨fun j => (3 ^ j * n + noteSum a j) / 2 ^ lift a j, ?_, ?_, ?_⟩
  · simp
  · change (3 ^ k * n + noteSum a k) / 2 ^ lift a k = n
    rw [← h]
    exact Nat.mul_div_cancel_left n (by positivity)
  · intro j hj
    change 2 ^ a j * ((3 ^ (j + 1) * n + noteSum a (j + 1)) / 2 ^ lift a (j + 1)) =
      3 * ((3 ^ j * n + noteSum a j) / 2 ^ lift a j) + 1
    obtain ⟨u, hu⟩ := dvd_partial h (Nat.le_of_lt hj)
    obtain ⟨w, hw⟩ := dvd_partial h (Nat.succ_le_of_lt hj)
    rw [hu, hw, Nat.mul_div_cancel_left _ (by positivity),
      Nat.mul_div_cancel_left _ (by positivity)]
    have key : 2 ^ lift a j * (2 ^ a j * w) = 2 ^ lift a j * (3 * u + 1) := by
      calc 2 ^ lift a j * (2 ^ a j * w) = 2 ^ lift a (j + 1) * w := by
            rw [lift_succ, pow_add]; ring
        _ = 3 ^ (j + 1) * n + noteSum a (j + 1) := hw.symm
        _ = 3 * (3 ^ j * n + noteSum a j) + 2 ^ lift a j := by rw [noteSum_succ]; ring
        _ = 3 * (2 ^ lift a j * u) + 2 ^ lift a j := by rw [hu]
        _ = 2 ^ lift a j * (3 * u + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) key

/-- **A circle closes on `n` exactly when a chain of members leads from `n` back to `n`.** -/
theorem closes_iff_chain {k : ℕ} {a : ℕ → ℕ} {n : ℕ} :
    Closes k a n ↔ ∃ x : ℕ → ℕ, x 0 = n ∧ x k = n ∧ Chain k a x := by
  constructor
  · exact Closes.chain
  · rintro ⟨x, h0, hk, hc⟩
    have := hc.closes (hk.trans h0.symm)
    rwa [h0] at this

/-- Every member of a chain but the last is odd, because the next link halves at least
once. -/
theorem Chain.odd {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (ha : ∀ i, i < k → 1 ≤ a i)
    {j : ℕ} (hj : j < k) : x j % 2 = 1 := by
  obtain ⟨e, he⟩ : ∃ e, a j = e + 1 := ⟨a j - 1, by have := ha j hj; omega⟩
  have h1 := h j hj
  rw [he, pow_succ] at h1
  have h2 : 2 * (2 ^ e * x (j + 1)) = 3 * x j + 1 := by rw [← h1]; ring
  generalize 2 ^ e * x (j + 1) = t at h2
  omega

/-! ## From the Collatz step to a chain, and back -/

theorem step_even (n : ℕ) : step (2 * n) = n := by
  unfold step
  split_ifs <;> omega

theorem step_odd {n : ℕ} (h : n % 2 = 1) : step n = 3 * n + 1 := by
  unfold step
  split_ifs <;> omega

/-- `s` halvings bring `2^s y` down to `y`. -/
theorem iterate_halve (s y : ℕ) : step^[s] (2 ^ s * y) = y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ s) 2, mul_assoc, step_even, ih]

/-- Along a chain, member `j` is the first member after `j` odd steps and their halvings. -/
theorem Chain.step_iterate {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) : ∀ j, j ≤ k → step^[j + lift a j] (x 0) = x j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hodd := h.odd ha (show j < k by omega)
    have e : j + 1 + lift a (j + 1) = a j + (1 + (j + lift a j)) := by
      rw [lift_succ]; omega
    rw [e, Function.iterate_add_apply, Function.iterate_add_apply, ih (by omega),
      Function.iterate_one, step_odd hodd, ← h j (by omega), iterate_halve]

/-- The orbit of 1 is `1, 4, 2`. -/
theorem iterate_one (r : ℕ) : step^[r] 1 = 1 ∨ step^[r] 1 = 2 ∨ step^[r] 1 = 4 := by
  induction r with
  | zero => left; rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- A number that the step brings back to itself, and that reaches 1, is 1, 2 or 4. -/
theorem periodic_of_reaches_one {n t r : ℕ} (ht : 0 < t) (h : step^[t] n = n)
    (hr : step^[r] n = 1) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hper : Function.IsPeriodicPt step t n := h
  have hmul : step^[t * r] n = n := hper.mul_const r
  have hle : r ≤ t * r := Nat.le_mul_of_pos_left r ht
  have hsplit : t * r = (t * r - r) + r := by omega
  rw [hsplit, Function.iterate_add_apply, hr] at hmul
  rw [← hmul]
  exact iterate_one _

/-- Every positive number reaches an odd one. -/
theorem exists_odd_iterate : ∀ n : ℕ, 0 < n → ∃ s, step^[s] n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      obtain ⟨s, hs⟩ := ih m (by omega) (by omega)
      exact ⟨s + 1, by rw [Function.iterate_succ_apply, step_even]; exact hs⟩
    · exact ⟨0, h1⟩

/-- The halvings after the odd step at `n`: the power of 2 in `3n + 1`. -/
def halvings (n : ℕ) : ℕ := (3 * n + 1).factorization 2

/-- The next odd number after the odd step at `n`. -/
def nextOdd (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ halvings n

theorem two_pow_halvings_mul (n : ℕ) : 2 ^ halvings n * nextOdd n = 3 * n + 1 := by
  unfold nextOdd halvings
  exact Nat.ordProj_mul_ordCompl_eq_self (3 * n + 1) 2

theorem nextOdd_odd (n : ℕ) : nextOdd n % 2 = 1 := by
  have h := Nat.not_dvd_ordCompl Nat.prime_two (show 3 * n + 1 ≠ 0 by omega)
  unfold nextOdd halvings
  generalize (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 = t at h ⊢
  omega

theorem one_le_halvings {n : ℕ} (h : n % 2 = 1) : 1 ≤ halvings n :=
  Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)

theorem iterate_nextOdd_odd {n : ℕ} (h : n % 2 = 1) (j : ℕ) : nextOdd^[j] n % 2 = 1 := by
  cases j with
  | zero => exact h
  | succ j => rw [Function.iterate_succ_apply']; exact nextOdd_odd _

/-- From an odd number, the odd numbers on its orbit are exactly its successive
`nextOdd`s. -/
theorem odd_return : ∀ t n : ℕ, n % 2 = 1 → step^[t] n % 2 = 1 →
    ∃ j, step^[t] n = nextOdd^[j] n ∧ (0 < t → 0 < j) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro n hn ht
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · exact ⟨0, rfl, fun h => absurd h (lt_irrefl 0)⟩
    · have hv := one_le_halvings hn
      have hmul := two_pow_halvings_mul n
      rcases Nat.lt_or_ge t (halvings n + 1) with hlt | hge
      · -- still among the halvings, so the value is even
        exfalso
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        obtain ⟨e, he⟩ : ∃ e, halvings n = s + (e + 1) := ⟨halvings n - s - 1, by omega⟩
        rw [Function.iterate_succ_apply, step_odd hn, ← hmul, he, pow_add, mul_assoc,
          iterate_halve, pow_succ] at ht
        have h0 : (2 ^ e * 2 * nextOdd n) % 2 = 0 := by
          rw [show 2 ^ e * 2 * nextOdd n = 2 * (2 ^ e * nextOdd n) by ring]
          exact Nat.mul_mod_right 2 _
        omega
      · -- past the halvings: start again from the next odd number
        obtain ⟨r, rfl⟩ : ∃ r, t = r + (halvings n + 1) := ⟨t - (halvings n + 1), by omega⟩
        have hstep : step^[halvings n + 1] n = nextOdd n := by
          rw [Function.iterate_succ_apply, step_odd hn, ← hmul, iterate_halve]
        rw [Function.iterate_add_apply, hstep] at ht ⊢
        obtain ⟨j, hj, _⟩ := ih r (by omega) (nextOdd n) (nextOdd_odd n) ht
        refine ⟨j + 1, ?_, fun _ => Nat.succ_pos j⟩
        rw [hj, Function.iterate_succ_apply]

/-- The successive odd numbers on an orbit form a chain, with the halvings as links. -/
theorem nextOdd_chain (o k : ℕ) :
    Chain k (fun j => halvings (nextOdd^[j] o)) (fun j => nextOdd^[j] o) := by
  intro j _
  change 2 ^ halvings (nextOdd^[j] o) * nextOdd^[j + 1] o = 3 * nextOdd^[j] o + 1
  rw [Function.iterate_succ_apply']
  exact two_pow_halvings_mul _

/-- An odd number that comes back to itself after `k` odd steps is a circle of `k` links
that closes on it. -/
theorem nextOdd_closes {o k : ℕ} (h : nextOdd^[k] o = o) :
    Closes k (fun j => halvings (nextOdd^[j] o)) o :=
  (nextOdd_chain o k).closes h

/-- If the circle conjecture holds, an odd number that the Collatz step brings back to
itself is 1. -/
theorem odd_cycle_eq_one (H : CircleConjecture) {o t : ℕ} (ho : o % 2 = 1) (ht : 0 < t)
    (h : step^[t] o = o) : o = 1 := by
  obtain ⟨k, hk, hk0⟩ := odd_return t o ho (by rw [h]; exact ho)
  rw [h] at hk
  have hc := nextOdd_closes hk.symm
  have ha : ∀ i, i < k → 1 ≤ halvings (nextOdd^[i] o) := fun i _ =>
    one_le_halvings (iterate_nextOdd_odd ho i)
  exact hc.eq_one_of_fourths (hk0 ht) (H k _ o (hk0 ht) ha hc)

/-- **The equivalence.** The circle conjecture holds exactly when 1, 2 and 4 are the only
numbers the Collatz step brings back to themselves. -/
theorem noOtherCycle_iff_circleConjecture : NoOtherCycle ↔ CircleConjecture := by
  constructor
  · intro H k a n hk ha hc i hi
    obtain ⟨x, h0, hkk, hch⟩ := hc.chain
    have hret : x k = x 0 := hkk.trans h0.symm
    have hper : Function.IsPeriodicPt step (k + lift a k) (x 0) := by
      have h1 := hch.step_iterate ha k le_rfl
      rw [hret] at h1
      exact h1
    have hone : ∀ j, j < k → x j = 1 := by
      intro j hj
      have hodd := hch.odd ha hj
      have hp : step^[k + lift a k] (x j) = x j := by
        have h1 := hper.apply_iterate (j + lift a j)
        rw [hch.step_iterate ha j hj.le] at h1
        exact h1
      rcases H (x j) (k + lift a k) (by omega) (by omega) hp with h | h | h <;> omega
    have hi1 : x (i + 1) = 1 := by
      rcases Nat.lt_or_ge (i + 1) k with h | h
      · exact hone _ h
      · have e : i + 1 = k := by omega
        rw [e, hret]
        exact hone 0 hk
    have h4 := hch i hi
    rw [hi1, hone i hi] at h4
    have h5 : 2 ^ a i = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (le_refl 2) h5
  · intro H n t hn ht h
    obtain ⟨s, hs⟩ := exists_odd_iterate n hn
    have hper : Function.IsPeriodicPt step t n := h
    have hpo : step^[t] (step^[s] n) = step^[s] n := hper.apply_iterate s
    have ho1 : step^[s] n = 1 := odd_cycle_eq_one H hs ht hpo
    exact periodic_of_reaches_one ht h ho1

/-! ## The same circle, tempered -/

private theorem link_log {a x x' : ℕ} (h : 2 ^ a * x' = 3 * x + 1) (hx : 0 < x)
    (hx' : 0 < x') :
    P + logb 2 (1 + 1 / (3 * (x : ℝ))) = (a : ℝ) - 1 + logb 2 x' - logb 2 x := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hxr' : (0 : ℝ) < x' := by exact_mod_cast hx'
  have hR : (2 : ℝ) ^ a * x' = 3 * x + 1 := by exact_mod_cast h
  have h2a : (2 : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3x : (3 : ℝ) * x ≠ 0 := mul_ne_zero (by norm_num) hxr.ne'
  have e1 : (1 : ℝ) + 1 / (3 * x) = 2 ^ a * x' / (3 * x) := by
    rw [hR]; field_simp
  have e2 : logb 2 ((2 : ℝ) ^ a * x' / (3 * x)) = a + logb 2 x' - (logb 2 3 + logb 2 x) := by
    rw [logb_div (mul_ne_zero h2a hxr'.ne') h3x, logb_mul h2a hxr'.ne',
      logb_mul (by norm_num) hxr.ne', logb_pow, logb_self_eq_one (by norm_num)]
    ring
  have e3 : P = logb 2 3 - 1 := by
    unfold P
    rw [logb_div (by norm_num) (by norm_num), logb_self_eq_one (by norm_num)]
  rw [e1, e2, e3]
  ring

private theorem Chain.tempered_upto {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x)
    (hx : ∀ j, j ≤ k → 0 < x j) : ∀ j, j ≤ k →
    ∑ i ∈ range j, (P + logb 2 (1 + 1 / (3 * (x i : ℝ)))) =
      (lift a j : ℝ) - j + logb 2 (x j) - logb 2 (x 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [sum_range_succ, ih (by omega),
      link_log (h j (by omega)) (hx j (by omega)) (hx (j + 1) hj), lift_succ]
    push_cast
    ring

/-- The members of a chain that returns to its start are all positive. -/
theorem Chain.pos {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (ha : ∀ i, i < k → 1 ≤ a i)
    (hk : 0 < k) (hc : x k = x 0) : ∀ j, j ≤ k → 0 < x j := by
  intro j hj
  rcases Nat.lt_or_ge j k with h1 | h1
  · have := h.odd ha h1
    omega
  · have e : j = k := by omega
    have := h.odd ha hk
    rw [e, hc]
    omega

/-- **A cycle is a circle of tempered 5ths that closes.** Each 5th of the chain is a pure
5th `P` widened by `log₂(1 + 1/(3x))`, the one beat that the step adds at member `x`, and
the `k` of them add up to exactly `m - k` octaves. -/
theorem Chain.tempered {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (ha : ∀ i, i < k → 1 ≤ a i)
    (hk : 0 < k) (hc : x k = x 0) :
    ∑ j ∈ range k, (P + logb 2 (1 + 1 / (3 * (x j : ℝ)))) = (lift a k : ℝ) - k := by
  rw [h.tempered_upto (h.pos ha hk hc) k le_rfl, hc]
  ring

/-- **The comma a cycle must temper out.** The `k` pure 5ths fall short of the `m - k`
octaves, and by no more than `k` times the widening at `B`, if no member is below `B`. -/
theorem Chain.comma_bounds {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) {B : ℕ} (hB : 0 < B)
    (hx : ∀ j, j < k → B ≤ x j) :
    (k : ℝ) * P < (lift a k : ℝ) - k ∧
      (lift a k : ℝ) - k ≤ k * (P + logb 2 (1 + 1 / (3 * (B : ℝ)))) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hw : ∀ j, j < k → 0 < logb 2 (1 + 1 / (3 * (x j : ℝ))) ∧
      logb 2 (1 + 1 / (3 * (x j : ℝ))) ≤ logb 2 (1 + 1 / (3 * (B : ℝ))) := by
    intro j hj
    have hBx : (B : ℝ) ≤ x j := by exact_mod_cast hx j hj
    have hxr : (0 : ℝ) < x j := lt_of_lt_of_le hBr hBx
    have h1 : (0 : ℝ) < 1 / (3 * (x j : ℝ)) := by positivity
    have h2 : 1 / (3 * (x j : ℝ)) ≤ 1 / (3 * (B : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨logb_pos (by norm_num) (by linarith),
      logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)⟩
  rw [← h.tempered ha hk hc]
  constructor
  · have e : (k : ℝ) * P = ∑ _j ∈ range k, P := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [e]
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj => by
      have := (hw j (mem_range.mp hj)).1
      linarith
  · have e : (k : ℝ) * (P + logb 2 (1 + 1 / (3 * (B : ℝ)))) =
        ∑ _j ∈ range k, (P + logb 2 (1 + 1 / (3 * (B : ℝ)))) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [e]
    exact sum_le_sum fun j hj => by
      have := (hw j (mem_range.mp hj)).2
      linarith

/-! ## Which circles could close: comma space

A cycle's `k` pure 5ths fall short of its octaves by less than `k` beats at its lowest
member (`Chain.comma_bounds`). So a cycle with no low member needs a circle whose 5ths fall
short by very little, and the circles of comma space are the records for that
(`Records.lean`). A `TwoStep` state is exactly a state of comma space
(`twoStep_iff_isFarey`, `commaSpace_iff_isFarey`). -/

/-- **A fraction strictly inside a bracket of comma space has at least the bracket's two
sizes together.** If `d/m < D/N < d'/m'` and `m d' = d m' + 1`, then `m + m' ≤ N`. -/
theorem between_bracket {m d m' d' N D : ℕ} (hu : m * d' = d * m' + 1)
    (h1 : d * N < m * D) (h2 : D * m' < N * d') : m + m' ≤ N := by
  have e1 : N * (m * d') = N * (d * m') + N := by rw [hu]; ring
  have e2 : m * (D * m' + 1) ≤ m * (N * d') := Nat.mul_le_mul_left m h2
  have e3 : (d * N + 1) * m' ≤ m * D * m' := Nat.mul_le_mul_right m' h1
  nlinarith [e1, e2, e3]

/-- `m'` 5ths, each widened by one beat at `B`, still fall short of `d'` octaves: the same
thing as a comparison of whole numbers. -/
theorem widened_short {m' d' B : ℕ} (hB : 0 < B)
    (h : (3 * B + 1) ^ m' < 2 ^ (d' + m') * B ^ m') :
    (m' : ℝ) * (P + logb 2 (1 + 1 / (3 * (B : ℝ)))) < d' := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have e : P + logb 2 (1 + 1 / (3 * (B : ℝ))) = logb 2 ((3 * B + 1) / (2 * B)) := by
    unfold P
    rw [← logb_mul (x := (3 : ℝ) / 2) (y := 1 + 1 / (3 * (B : ℝ))) (by norm_num)
      (by positivity)]
    congr 1
    field_simp
  have hlt : ((3 * (B : ℝ) + 1) / (2 * B)) ^ m' < 2 ^ d' := by
    rw [div_pow, div_lt_iff₀ (by positivity), mul_pow, ← mul_assoc, ← pow_add]
    exact_mod_cast h
  rw [e, ← logb_pow]
  calc logb 2 (((3 * (B : ℝ) + 1) / (2 * B)) ^ m') < logb 2 (2 ^ d') :=
        logb_lt_logb (by norm_num) (by positivity) hlt
    _ = d' := by rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]

/-- **A cycle with no low member lies past the next circle of comma space.** Take a state
of comma space: `m` 5ths just over `d` octaves, `m'` 5ths just under `d'`, and the circle
`N = m + m'`. If the `m'` 5ths still fall short when each is widened by one beat at `B`,
then a cycle with no member below `B` has at least `N` links. -/
theorem Chain.past_circle {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) {B : ℕ} (hB : 0 < B)
    (hx : ∀ j, j < k → B ≤ x j) {N D m d m' d' : ℕ} (hts : TwoStep P N D m d m' d')
    (hw : (3 * B + 1) ^ m' < 2 ^ (d' + m') * B ^ m') : N ≤ k := by
  obtain ⟨hlo, hhi⟩ := h.comma_bounds ha hk hc hB hx
  have hw' := widened_short (d' := d') hB hw
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hts.hm
  have hmr' : (0 : ℝ) < m' := by exact_mod_cast hts.hm'
  have hP : 0 < P := log2_fifth_pos
  have hkl : k ≤ lift a k := by
    have h3 : (k : ℝ) < lift a k := by linarith [mul_pos hkr hP]
    exact_mod_cast h3.le
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hkl
  have hEr : (lift a k : ℝ) - k = E := by rw [hE]; push_cast; ring
  rw [hEr] at hlo hhi
  have h1 : d * k < m * E := by
    have h3 : (d : ℝ) * k < m * E := by
      calc (d : ℝ) * k < m * P * k := mul_lt_mul_of_pos_right hts.above hkr
        _ = m * (k * P) := by ring
        _ < m * E := mul_lt_mul_of_pos_left hlo hmr
    exact_mod_cast h3
  have h2 : E * m' < k * d' := by
    have h3 : (E : ℝ) * m' < k * d' := by
      calc (E : ℝ) * m' ≤ k * (P + logb 2 (1 + 1 / (3 * (B : ℝ)))) * m' :=
            mul_le_mul_of_nonneg_right hhi hmr'.le
        _ = k * (m' * (P + logb 2 (1 + 1 / (3 * (B : ℝ))))) := by ring
        _ < k * d' := mul_lt_mul_of_pos_left hw' hkr
    exact_mod_cast h3
  have hu : m * d' = d * m' + 1 := by
    have h3 := hts.hu
    rw [hts.hN, hts.hD] at h3
    nlinarith [h3]
  rw [hts.hN]
  exact between_bracket hu h1 h2

/-! ## Checking the low starts -/

/-- Every positive start below `B` reaches 1. -/
def ChecksTo (B : ℕ) : Prop := ∀ n, 0 < n → n < B → ∃ t, step^[t] n = 1

theorem step_pos {n : ℕ} (h : 0 < n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

theorem iterate_pos {n : ℕ} (h : 0 < n) (t : ℕ) : 0 < step^[t] n := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact step_pos ih

/-- With every start below `B` reaching 1, a chain that returns to its start either starts
on 1 or has no member below `B`. -/
theorem Chain.one_or_ge {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) {B : ℕ}
    (hcheck : ChecksTo B) : x 0 = 1 ∨ ∀ j, j < k → B ≤ x j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, j, hj, hlt⟩ := hcon
  have hodd0 := h.odd ha hk
  have hoddj := h.odd ha hj
  obtain ⟨r, hr⟩ := hcheck (x j) (by omega) hlt
  have hper : step^[k + lift a k] (x 0) = x 0 := by
    have h2 := h.step_iterate ha k le_rfl
    rw [hc] at h2
    exact h2
  have hreach : step^[r + (j + lift a j)] (x 0) = 1 := by
    rw [Function.iterate_add_apply, h.step_iterate ha j hj.le, hr]
  rcases periodic_of_reaches_one (by omega) hper hreach with h' | h' | h' <;> omega

/-- A chain that returns to its start, and starts on 1, is a circle of 4ths. -/
theorem Chain.fourths_of_one {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hc : x k = x 0) (h1 : x 0 = 1) :
    ∀ i, i < k → a i = 2 := by
  have key : ∀ i, i ≤ k → x i = 1 ∧ ∀ j, j < i → a j = 2 := by
    intro i
    induction i with
    | zero => intro _; exact ⟨h1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ i ih =>
      intro hi
      obtain ⟨hxi, hai⟩ := ih (by omega)
      have hlink := h i (by omega)
      rw [hxi] at hlink
      have hodd : x (i + 1) % 2 = 1 := by
        rcases Nat.lt_or_ge (i + 1) k with h2 | h2
        · exact h.odd ha h2
        · have e : i + 1 = k := by omega
          rw [e, hc, h1]
      have hai1 := ha i (by omega)
      have hle : a i ≤ 2 := by
        by_contra hgt
        have h8 : 2 ^ 3 ≤ 2 ^ a i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h9 := Nat.mul_le_mul h8 (show 1 ≤ x (i + 1) by omega)
        omega
      have h2 : a i = 2 ∧ x (i + 1) = 1 := by
        rcases (by omega : a i = 1 ∨ a i = 2) with e | e
        · rw [e] at hlink; omega
        · rw [e] at hlink; exact ⟨e, by omega⟩
      refine ⟨h2.2, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j i with h3 | h3
      · exact hai j h3
      · have e : j = i := by omega
        rw [e]; exact h2.1
  exact fun i hi => (key k le_rfl).2 i hi

/-- **A circle that closes is the circle of 4ths, or it is long.** If every start below `B`
reaches 1, and the `m'` 5ths of a state of comma space still fall short when each is widened
by one beat at `B`, then a circle that closes is the circle of 4ths or has at least
`N = m + m'` links. -/
theorem Closes.fourths_or_long {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hc : Closes k a n) (hk : 0 < k)
    (ha : ∀ i, i < k → 1 ≤ a i) {B : ℕ} (hB : 0 < B) (hcheck : ChecksTo B)
    {N D m d m' d' : ℕ} (hts : TwoStep P N D m d m' d')
    (hw : (3 * B + 1) ^ m' < 2 ^ (d' + m') * B ^ m') :
    (∀ i, i < k → a i = 2) ∨ N ≤ k := by
  obtain ⟨x, h0, hkk, hch⟩ := hc.chain
  have hret : x k = x 0 := hkk.trans h0.symm
  rcases hch.one_or_ge ha hk hret hcheck with h1 | hge
  · exact Or.inl (hch.fourths_of_one ha hret h1)
  · exact Or.inr (hch.past_circle ha hk hret hB hge hts hw)

/-- The circle conjecture for circles of fewer than `N` links. -/
def CircleConjectureBelow (N : ℕ) : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℕ) (n : ℕ), 0 < k → k < N → (∀ i, i < k → 1 ≤ a i) → Closes k a n →
    ∀ i, i < k → a i = 2

/-- The circle conjecture is the conjecture for circles of every length. -/
theorem circleConjecture_iff_below : CircleConjecture ↔ ∀ N, CircleConjectureBelow N :=
  ⟨fun H _ k a n hk _ ha hc => H k a n hk ha hc,
    fun H k a n hk ha hc => H (k + 1) k a n hk (Nat.lt_succ_self k) ha hc⟩

/-- **The circle conjecture below a circle of comma space**, from a check of the low
starts. -/
theorem circleConjectureBelow_of_checks {B : ℕ} (hB : 0 < B) (hcheck : ChecksTo B)
    {N D m d m' d' : ℕ} (hts : TwoStep P N D m d m' d')
    (hw : (3 * B + 1) ^ m' < 2 ^ (d' + m') * B ^ m') : CircleConjectureBelow N := by
  intro k a n hk hkN ha hc
  rcases hc.fourths_or_long hk ha hB hcheck hts hw with h | h
  · exact h
  · omega

/-- **The same in Collatz terms.** An odd number other than 1 that comes back to itself
does so after at least `N` odd steps. -/
theorem odd_cycle_long {B : ℕ} (hB : 0 < B) (hcheck : ChecksTo B) {N D m d m' d' : ℕ}
    (hts : TwoStep P N D m d m' d') (hw : (3 * B + 1) ^ m' < 2 ^ (d' + m') * B ^ m')
    {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ≠ 1) (hk : 0 < k) (h : nextOdd^[k] o = o) :
    N ≤ k := by
  have hc := nextOdd_closes h
  have ha : ∀ i, i < k → 1 ≤ halvings (nextOdd^[i] o) := fun i _ =>
    one_le_halvings (iterate_nextOdd_odd ho i)
  rcases hc.fourths_or_long hk ha hB hcheck hts hw with h4 | h4
  · exact absurd (hc.eq_one_of_fourths hk h4) ho1
  · exact h4

/-- Within `f` steps from `n` the orbit goes below `n₀`. -/
def dropsWithin : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n₀, n => decide (step n < n₀) || dropsWithin f n₀ (step n)

theorem dropsWithin_spec : ∀ f n₀ n : ℕ, dropsWithin f n₀ n = true →
    ∃ t, step^[t] n < n₀ := by
  intro f
  induction f with
  | zero => intro n₀ n h; simp [dropsWithin] at h
  | succ f ih =>
    intro n₀ n h
    rw [dropsWithin, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨1, h⟩
    · obtain ⟨t, ht⟩ := ih n₀ (step n) h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

/-- Each of the `c` starts from `n` upward drops below itself within `f` steps. -/
def checkFrom (f : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => dropsWithin f n n && checkFrom f c (n + 1)

theorem checkFrom_spec (f : ℕ) : ∀ c n : ℕ, checkFrom f c n = true →
    ∀ i, i < c → dropsWithin f (n + i) (n + i) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    rw [checkFrom, Bool.and_eq_true] at h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h.1
    · have h2 := ih (n + 1) h.2 (i - 1) (by omega)
      rwa [show n + 1 + (i - 1) = n + i by omega] at h2

/-- If each start from 2 to `c + 1` drops below itself, every start below `c + 2` reaches
1. -/
theorem checksTo_of_checkFrom {f c : ℕ} (h : checkFrom f c 2 = true) : ChecksTo (c + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hlt
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · exact ⟨0, show n = 1 by omega⟩
    · have hd := checkFrom_spec f c 2 h (n - 2) (by omega)
      rw [show 2 + (n - 2) = n by omega] at hd
      obtain ⟨t, ht⟩ := dropsWithin_spec f n n hd
      obtain ⟨t', ht'⟩ := ih (step^[t] n) ht (iterate_pos hn t) (by omega)
      exact ⟨t' + t, by rw [Function.iterate_add_apply]; exact ht'⟩

/-- Each start from `lo + c` down to `lo + 1` is 1, or drops below itself within `f`
steps. Counting down keeps every start a plain numeral for the kernel. -/
def checkRange (f lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 =>
    (decide (lo + (c + 1) = 1) || dropsWithin f (lo + (c + 1)) (lo + (c + 1))) &&
      checkRange f lo c

theorem checkRange_spec (f lo : ℕ) : ∀ c : ℕ, checkRange f lo c = true →
    ∀ n, lo < n → n ≤ lo + c → n = 1 ∨ dropsWithin f n n = true := by
  intro c
  induction c with
  | zero => intro _ n hn hle; omega
  | succ c ih =>
    intro h n hn hle
    rw [checkRange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge n (lo + (c + 1)) with h1 | h1
    · exact ih h.2 n hn (by omega)
    · have e : n = lo + (c + 1) := by omega
      rw [e]
      exact h.1

/-- **Extending a check.** If every start up to `lo` reaches 1, and each of the next `c`
drops below itself, then every start up to `lo + c` reaches 1. A long check is made in
ranges, so that each stays small for the kernel. -/
theorem ChecksTo.extend {f lo c : ℕ} (h0 : ChecksTo (lo + 1))
    (h : checkRange f lo c = true) : ChecksTo (lo + c + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hlt
    rcases Nat.lt_or_ge lo n with h1 | h1
    · rcases checkRange_spec f lo c h n h1 (by omega) with rfl | hd
      · exact ⟨0, rfl⟩
      · obtain ⟨t, ht⟩ := dropsWithin_spec f n n hd
        obtain ⟨t', ht'⟩ := ih (step^[t] n) ht (iterate_pos hn t) (by omega)
        exact ⟨t' + t, by rw [Function.iterate_add_apply]; exact ht'⟩
    · exact h0 n hn (by omega)

/-! ### The circles 41, 306, 971 and 15601 -/

/-- Every start below 387 reaches 1, checked by the kernel. -/
theorem checksTo_387 : ChecksTo 387 :=
  checksTo_of_checkFrom (f := 100) (c := 385) (by decide +kernel)

/-- Every start below 27114 reaches 1, checked by the kernel. -/
theorem checksTo_27114 : ChecksTo 27114 :=
  checksTo_of_checkFrom (f := 180) (c := 27112) (by decide +kernel)

private theorem checksTo_55114 : ChecksTo 55114 :=
  checksTo_27114.extend (f := 300) (lo := 27113) (c := 28000) (by decide +kernel)

private theorem checksTo_83114 : ChecksTo 83114 :=
  checksTo_55114.extend (f := 300) (lo := 55113) (c := 28000) (by decide +kernel)

/-- Every start below 99781 reaches 1, checked by the kernel in ranges. -/
theorem checksTo_99781 : ChecksTo 99781 :=
  checksTo_83114.extend (f := 300) (lo := 83113) (c := 16667) (by decide +kernel)

/-- The state of comma space at the 306 circle: 53 5ths just over 31 octaves, 253 just
under 148. -/
theorem twoStep_306 : TwoStep P 306 179 53 31 253 148 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by unfold P; push_cast; linarith, by unfold P; push_cast; linarith⟩

/-- The state of comma space at the 971 circle: 665 5ths just over 389 octaves, 306 just
under 179. -/
theorem twoStep_971 : TwoStep P 971 568 665 389 306 179 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by unfold P; push_cast; linarith, by unfold P; push_cast; linarith⟩

/-- The state of comma space at the 15601 circle: 665 5ths just over 389 octaves, 14936
just under 8737. -/
theorem twoStep_15601 : TwoStep P 15601 9126 665 389 14936 8737 := by
  obtain ⟨lo, hi⟩ := log2_fifth_bounds
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by unfold P; push_cast; linarith, by unfold P; push_cast; linarith⟩

/-- **The circle conjecture holds for circles of fewer than 41 links.** -/
theorem circleConjectureBelow_41 : CircleConjectureBelow 41 :=
  circleConjectureBelow_of_checks (by norm_num) checksTo_387 twoStep_41 (by norm_num)

set_option exponentiation.threshold 500 in
/-- **The circle conjecture holds for circles of fewer than 306 links.** -/
theorem circleConjectureBelow_306 : CircleConjectureBelow 306 :=
  circleConjectureBelow_of_checks (by norm_num) checksTo_27114 twoStep_306 (by norm_num)

set_option exponentiation.threshold 500 in
/-- **A Collatz cycle other than `1, 4, 2` has at least 306 odd steps.** -/
theorem odd_cycle_ge_306 {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ≠ 1) (hk : 0 < k)
    (h : nextOdd^[k] o = o) : 306 ≤ k :=
  odd_cycle_long (by norm_num) checksTo_27114 twoStep_306 (by norm_num) ho ho1 hk h

set_option exponentiation.threshold 1000 in
/-- **The circle conjecture holds for circles of fewer than 971 links.** -/
theorem circleConjectureBelow_971 : CircleConjectureBelow 971 :=
  circleConjectureBelow_of_checks (by norm_num) checksTo_99781 twoStep_971 (by norm_num)

set_option exponentiation.threshold 1000 in
/-- **A Collatz cycle other than `1, 4, 2` has at least 971 odd steps.** -/
theorem odd_cycle_ge_971 {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ≠ 1) (hk : 0 < k)
    (h : nextOdd^[k] o = o) : 971 ≤ k :=
  odd_cycle_long (by norm_num) checksTo_99781 twoStep_971 (by norm_num) ho ho1 hk h

set_option exponentiation.threshold 30000 in
/-- If every start below 80,497,517 reaches 1, the circle conjecture holds for circles of
fewer than 15,601 links. That check is not made here. -/
theorem circleConjectureBelow_15601 (hcheck : ChecksTo 80497517) :
    CircleConjectureBelow 15601 :=
  circleConjectureBelow_of_checks (by norm_num) hcheck twoStep_15601 (by norm_num)

end Collatz

end TuningLean
