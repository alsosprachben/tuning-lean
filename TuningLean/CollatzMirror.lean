import Mathlib
import TuningLean.Collatz

/-!
# The mirror: circles that overshoot, and the step `3n - 1`

`Collatz.lean` is about circles whose pure 5ths fall short of their octaves, which belong
to the step `3n + 1`. The circles of this project's articles, of 12, 53, 359 and 665 5ths,
overshoot. They belong to the mirror step, which halves an even number and sends an odd `n`
to `3n - 1`. That step has three known cycles, through 1, 5 and 17 (`knownM`), and the
conjecture is that it has no others.

**The mirrored test.** A circle of `k` links (as in `Collatz.lean`) *closes over on `n`*
when its notes add up to `n` times `3^k - 2^m` (`ClosesOver`). Three circles are known to
do so: the 5th on 1, the whole tone on 5, and the apotome on 17 (`fifth_circle`,
`tone_circle`, `apotome_circle`).

**The conjecture, and the equivalence.** `MirrorConjecture`: a circle that closes over
closes on a member of the three known cycles. `noOtherCycleM_iff_mirrorConjecture`: this
holds exactly when the mirror step brings no other number back to itself
(`NoOtherCycleM`). **Neither statement is proved here.**

**The same thing as a tempered circle.** A circle closes over on `n` exactly when whole
numbers lead from `n` back to `n`, each the one before up a 12th, less one, down `a i`
octaves (`ChainM`, `closesOver_iff_chain`). Taking one from `3x` narrows that 5th by one
beat.

* `ChainM.tempered`: the `k` 5ths, each narrowed by its one beat, add up to exactly `m - k`
  octaves.
* `ChainM.comma_bounds`: so the pure 5ths overshoot the octaves, by no more than `k` beats
  at the lowest member.

**Which circles could close over: comma space.**

* `ChainM.past_circle`: take a state of comma space, `m` 5ths just over `d` octaves and
  `m'` just under `d'`. If the `m` 5ths still overshoot when each is narrowed by one beat
  at `B` (`narrowed_over`), a cycle with no member below `B` has at least `N = m + m'`
  links.
* `ChecksToM`, `ClosesOver.known_or_long`, `mirrorConjectureBelow_of_checks`,
  `odd_cycle_longM`: so if every start below `B` falls into a known cycle, a circle that
  closes over closes on a member of one, or has at least `N` links.
* `checksToM_296`, `checksToM_8461`, `checksToM_112270`: those checks, made by Lean's
  kernel.
* `mirrorConjectureBelow_53`, `mirrorConjectureBelow_359`, `mirrorConjectureBelow_665`,
  `odd_cycle_ge_665`: so the mirror conjecture holds for circles of fewer than 665 links,
  and a cycle of `3n - 1` other than the three known has at least 665 odd steps.
* `mirrorConjectureBelow_15601`: the same below 15601 links, on the hypothesis that every
  start below 5,077,797 falls into a known cycle. That check is not made here.

**Our circles do not close.** The known cycles have no odd member above 91, so a circle
that closes over on one of them has every 5th narrowed by at least one beat at 91
(`ClosesOver.lift_lt_of_known`). That is far more than the commas of our circles:

* `no_circle_12`, `no_circle_53`, `no_circle_359`: no circle of twelve 5ths over seven
  octaves closes over, nor of 53 over 31, nor of 359 over 210. Beats do not temper out the
  Pythagorean comma, Mercator's comma, or the comma of 359.

The 665 circle is not covered: it is the first that these bounds leave open.
-/

open Real Finset

namespace TuningLean

namespace Collatz

open HybridMean

/-! ## The mirror step -/

/-- The mirror step: halve an even number, triple an odd one and take one away. -/
def stepM (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n - 1

/-- The numbers of the three known cycles of the mirror step: `1, 2`; `5, 14, 7, 20, 10`;
and the eighteen through 17. -/
def knownM : List ℕ :=
  [1, 2, 5, 14, 7, 20, 10, 17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272,
    136, 68, 34]

/-- **The cycle half of the mirror conjecture**, as usually stated: the mirror step brings
no positive number back to itself except those of the three known cycles. -/
def NoOtherCycleM : Prop :=
  ∀ n t : ℕ, 0 < n → 0 < t → stepM^[t] n = n → n ∈ knownM

theorem stepM_even (n : ℕ) : stepM (2 * n) = n := by
  unfold stepM
  split_ifs <;> omega

theorem stepM_odd {n : ℕ} (h : n % 2 = 1) : stepM n = 3 * n - 1 := by
  unfold stepM
  split_ifs <;> omega

theorem stepM_pos {n : ℕ} (h : 0 < n) : 0 < stepM n := by
  unfold stepM
  split_ifs <;> omega

theorem iterateM_pos {n : ℕ} (h : 0 < n) (t : ℕ) : 0 < stepM^[t] n := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact stepM_pos ih

theorem iterate_halveM (s y : ℕ) : stepM^[s] (2 ^ s * y) = y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ s) 2, mul_assoc, stepM_even, ih]

/-- The known cycles are closed under the mirror step. -/
theorem stepM_mem_knownM : ∀ y ∈ knownM, stepM y ∈ knownM := by decide

/-- The known cycles have no odd member above 91. -/
theorem knownM_odd_le : ∀ y ∈ knownM, y % 2 = 1 → y ≤ 91 := by decide

theorem iterate_mem_knownM {c : ℕ} (hc : c ∈ knownM) (r : ℕ) : stepM^[r] c ∈ knownM := by
  induction r with
  | zero => exact hc
  | succ r ih => rw [Function.iterate_succ_apply']; exact stepM_mem_knownM _ ih

/-- A number that the mirror step brings back to itself, and that reaches a known cycle,
is in one. -/
theorem periodic_of_reaches_knownM {n t r : ℕ} (ht : 0 < t) (h : stepM^[t] n = n)
    (hr : stepM^[r] n ∈ knownM) : n ∈ knownM := by
  have hper : Function.IsPeriodicPt stepM t n := h
  have hmul : stepM^[t * r] n = n := hper.mul_const r
  have hle : r ≤ t * r := Nat.le_mul_of_pos_left r ht
  have hsplit : t * r = (t * r - r) + r := by omega
  rw [hsplit, Function.iterate_add_apply] at hmul
  rw [← hmul]
  exact iterate_mem_knownM hr _

theorem exists_odd_iterateM : ∀ n : ℕ, 0 < n → ∃ s, stepM^[s] n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      obtain ⟨s, hs⟩ := ih m (by omega) (by omega)
      exact ⟨s + 1, by rw [Function.iterate_succ_apply, stepM_even]; exact hs⟩
    · exact ⟨0, h1⟩

/-! ## The mirrored test -/

/-- The circle of `k` links `a` **closes over on `n`**: its pure 5ths overshoot its
octaves, and its notes add up to `n` times `3^k - 2^m`. -/
def ClosesOver (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  3 ^ k * n = 2 ^ lift a k * n + noteSum a k

instance (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : Decidable (ClosesOver k a n) := by
  unfold ClosesOver
  infer_instance

/-- One 5th down: the comma is the 5th `3/2` itself, and the circle closes over on 1. -/
theorem fifth_circle : ClosesOver 1 (fun _ => 1) 1 := by decide

/-- A 5th down and a 4th up: the comma is the whole tone `9/8`, and the circle closes over
on 5. -/
theorem tone_circle : ClosesOver 2 (fun i => if i = 1 then 2 else 1) 5 := by decide

/-- The links of the apotome circle: seven links, the fourth a 4th up and the last raised
four octaves. -/
def apotomeLinks (i : ℕ) : ℕ := if i = 3 then 2 else if i = 6 then 4 else 1

/-- **The apotome circle.** Its notes are 729, 486, 324, 216, 288, 192 and 128, its comma
is the apotome `2187/2048`, and it closes over on 17: the notes add up to `17 × 139`. -/
theorem apotome_circle :
    noteSum apotomeLinks 7 = 729 + 486 + 324 + 216 + 288 + 192 + 128 ∧
      3 ^ 7 - 2 ^ lift apotomeLinks 7 = 139 ∧ ClosesOver 7 apotomeLinks 17 := by
  decide

/-- **The mirror conjecture, in our terms.** A circle that closes over closes on a member
of the three known cycles. -/
def MirrorConjecture : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℕ) (n : ℕ), 0 < k → (∀ i, i < k → 1 ≤ a i) → ClosesOver k a n →
    n ∈ knownM

/-! ## The chain of members -/

/-- A chain of `k` odd mirror steps: `x (j + 1)` is `x j` up a 12th, less one, down `a j`
octaves. -/
def ChainM (k : ℕ) (a x : ℕ → ℕ) : Prop := ∀ j, j < k → 2 ^ a j * x (j + 1) + 1 = 3 * x j

theorem ChainM.reach {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) :
    ∀ j, j ≤ k → 3 ^ j * x 0 = 2 ^ lift a j * x j + noteSum a j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [lift_succ, pow_add 2 (lift a j) (a j), noteSum_succ]
    calc 3 ^ (j + 1) * x 0 = 3 * (3 ^ j * x 0) := by ring
      _ = 3 * (2 ^ lift a j * x j + noteSum a j) := by rw [h1]
      _ = 2 ^ lift a j * (3 * x j) + 3 * noteSum a j := by ring
      _ = 2 ^ lift a j * (2 ^ a j * x (j + 1) + 1) + 3 * noteSum a j := by rw [← h2]
      _ = 2 ^ lift a j * 2 ^ a j * x (j + 1) + (3 * noteSum a j + 2 ^ lift a j) := by ring

/-- A mirror chain that returns to its first member is a circle that closes over on it. -/
theorem ChainM.closes {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : x k = x 0) :
    ClosesOver k a (x 0) := by
  have h1 := h.reach k le_rfl
  rw [hk] at h1
  exact h1

private theorem over_partial {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (h : ClosesOver k a n) {j : ℕ}
    (hj : j ≤ k) : ∃ u, 3 ^ j * n = noteSum a j + 2 ^ lift a j * u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨T, hT0⟩ := noteSum_split a 0 j d
  have hT : noteSum a (j + d) = 3 ^ d * noteSum a j + 2 ^ lift a j * T := by simpa using hT0
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (lift_mono a (Nat.le_add_right j d))
  have h1 : 3 ^ d * (3 ^ j * n) = 3 ^ d * noteSum a j + 2 ^ lift a j * (2 ^ e * n + T) := by
    calc 3 ^ d * (3 ^ j * n) = 3 ^ (j + d) * n := by ring
      _ = 2 ^ lift a (j + d) * n + noteSum a (j + d) := h
      _ = 2 ^ (lift a j + e) * n + (3 ^ d * noteSum a j + 2 ^ lift a j * T) := by
          rw [he, hT]
      _ = 3 ^ d * noteSum a j + 2 ^ lift a j * (2 ^ e * n + T) := by ring
  have hle : noteSum a j ≤ 3 ^ j * n := by
    have h2 : 3 ^ d * noteSum a j ≤ 3 ^ d * (3 ^ j * n) := by
      rw [h1]; exact Nat.le_add_right _ _
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  obtain ⟨W, hW⟩ := Nat.exists_eq_add_of_le hle
  have h2 : 3 ^ d * W = 2 ^ lift a j * (2 ^ e * n + T) := by
    rw [hW] at h1
    have h3 : 3 ^ d * noteSum a j + 3 ^ d * W =
        3 ^ d * noteSum a j + 2 ^ lift a j * (2 ^ e * n + T) := by
      rw [← h1]; ring
    exact Nat.add_left_cancel h3
  have h3 : 2 ^ lift a j ∣ W :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow _ _ (by norm_num))
      (Dvd.intro _ h2.symm)
  obtain ⟨u, hu⟩ := h3
  exact ⟨u, by rw [hW, hu]⟩

/-- A circle that closes over on `n` has a chain of whole-number members from `n` back to
`n`. -/
theorem ClosesOver.chain {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (h : ClosesOver k a n) :
    ∃ x : ℕ → ℕ, x 0 = n ∧ x k = n ∧ ChainM k a x := by
  refine ⟨fun j => (3 ^ j * n - noteSum a j) / 2 ^ lift a j, ?_, ?_, ?_⟩
  · simp
  · change (3 ^ k * n - noteSum a k) / 2 ^ lift a k = n
    have h' : 3 ^ k * n = 2 ^ lift a k * n + noteSum a k := h
    rw [h', Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left n (by positivity)
  · intro j hj
    change 2 ^ a j * ((3 ^ (j + 1) * n - noteSum a (j + 1)) / 2 ^ lift a (j + 1)) + 1 =
      3 * ((3 ^ j * n - noteSum a j) / 2 ^ lift a j)
    obtain ⟨u, hu⟩ := over_partial h (Nat.le_of_lt hj)
    obtain ⟨w, hw⟩ := over_partial h (Nat.succ_le_of_lt hj)
    have e1 : 3 ^ (j + 1) * n = 3 * (3 ^ j * n) := by ring
    rw [hu, hw, noteSum_succ, lift_succ, pow_add] at e1
    rw [hu, hw, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by positivity)]
    have key : 2 ^ lift a j * (2 ^ a j * w + 1) = 2 ^ lift a j * (3 * u) := by
      nlinarith [e1]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) key

/-- **A circle closes over on `n` exactly when a mirror chain leads from `n` back to
`n`.** -/
theorem closesOver_iff_chain {k : ℕ} {a : ℕ → ℕ} {n : ℕ} :
    ClosesOver k a n ↔ ∃ x : ℕ → ℕ, x 0 = n ∧ x k = n ∧ ChainM k a x := by
  constructor
  · exact ClosesOver.chain
  · rintro ⟨x, h0, hk, hc⟩
    have := hc.closes (hk.trans h0.symm)
    rwa [h0] at this

theorem ChainM.odd {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (ha : ∀ i, i < k → 1 ≤ a i)
    {j : ℕ} (hj : j < k) : x j % 2 = 1 := by
  obtain ⟨e, he⟩ : ∃ e, a j = e + 1 := ⟨a j - 1, by have := ha j hj; omega⟩
  have h1 := h j hj
  rw [he, pow_succ] at h1
  have h2 : 2 * (2 ^ e * x (j + 1)) + 1 = 3 * x j := by rw [← h1]; ring
  generalize 2 ^ e * x (j + 1) = t at h2
  omega

/-- Along a mirror chain, member `j` is the first member after `j` odd steps and their
halvings. -/
theorem ChainM.step_iterate {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) : ∀ j, j ≤ k → stepM^[j + lift a j] (x 0) = x j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hodd := h.odd ha (show j < k by omega)
    have e : j + 1 + lift a (j + 1) = a j + (1 + (j + lift a j)) := by
      rw [lift_succ]; omega
    have e2 : 3 * x j - 1 = 2 ^ a j * x (j + 1) := by
      have h1 := h j (by omega)
      omega
    rw [e, Function.iterate_add_apply, Function.iterate_add_apply, ih (by omega),
      Function.iterate_one, stepM_odd hodd, e2, iterate_halveM]

/-! ## From the mirror step to a chain, and back -/

/-- The halvings after the odd mirror step at `n`: the power of 2 in `3n - 1`. -/
def halvingsM (n : ℕ) : ℕ := (3 * n - 1).factorization 2

/-- The next odd number after the odd mirror step at `n`. -/
def nextOddM (n : ℕ) : ℕ := (3 * n - 1) / 2 ^ halvingsM n

theorem two_pow_halvingsM_mul (n : ℕ) : 2 ^ halvingsM n * nextOddM n = 3 * n - 1 := by
  unfold nextOddM halvingsM
  exact Nat.ordProj_mul_ordCompl_eq_self (3 * n - 1) 2

theorem nextOddM_odd {n : ℕ} (hn : n % 2 = 1) : nextOddM n % 2 = 1 := by
  have h := Nat.not_dvd_ordCompl Nat.prime_two (show 3 * n - 1 ≠ 0 by omega)
  unfold nextOddM halvingsM
  generalize (3 * n - 1) / 2 ^ (3 * n - 1).factorization 2 = t at h ⊢
  omega

theorem one_le_halvingsM {n : ℕ} (h : n % 2 = 1) : 1 ≤ halvingsM n :=
  Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)

theorem iterate_nextOddM_odd {n : ℕ} (h : n % 2 = 1) (j : ℕ) : nextOddM^[j] n % 2 = 1 := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact nextOddM_odd ih

/-- The successive odd numbers on a mirror orbit form a mirror chain. -/
theorem nextOddM_chain {o : ℕ} (ho : o % 2 = 1) (k : ℕ) :
    ChainM k (fun j => halvingsM (nextOddM^[j] o)) (fun j => nextOddM^[j] o) := by
  intro j _
  change 2 ^ halvingsM (nextOddM^[j] o) * nextOddM^[j + 1] o + 1 = 3 * nextOddM^[j] o
  rw [Function.iterate_succ_apply', two_pow_halvingsM_mul]
  have := iterate_nextOddM_odd ho j
  omega

/-- An odd number that comes back to itself after `k` odd mirror steps is a circle of `k`
links that closes over on it. -/
theorem nextOddM_closes {o k : ℕ} (ho : o % 2 = 1) (h : nextOddM^[k] o = o) :
    ClosesOver k (fun j => halvingsM (nextOddM^[j] o)) o :=
  (nextOddM_chain ho k).closes h

/-- From an odd number, the odd numbers on its mirror orbit are exactly its successive
`nextOddM`s. -/
theorem odd_returnM : ∀ t n : ℕ, n % 2 = 1 → stepM^[t] n % 2 = 1 →
    ∃ j, stepM^[t] n = nextOddM^[j] n ∧ (0 < t → 0 < j) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro n hn ht
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · exact ⟨0, rfl, fun h => absurd h (lt_irrefl 0)⟩
    · have hv := one_le_halvingsM hn
      have hmul := two_pow_halvingsM_mul n
      rcases Nat.lt_or_ge t (halvingsM n + 1) with hlt | hge
      · exfalso
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        obtain ⟨e, he⟩ : ∃ e, halvingsM n = s + (e + 1) := ⟨halvingsM n - s - 1, by omega⟩
        rw [Function.iterate_succ_apply, stepM_odd hn, ← hmul, he, pow_add, mul_assoc,
          iterate_halveM, pow_succ] at ht
        have h0 : (2 ^ e * 2 * nextOddM n) % 2 = 0 := by
          rw [show 2 ^ e * 2 * nextOddM n = 2 * (2 ^ e * nextOddM n) by ring]
          exact Nat.mul_mod_right 2 _
        omega
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + (halvingsM n + 1) :=
          ⟨t - (halvingsM n + 1), by omega⟩
        have hstep : stepM^[halvingsM n + 1] n = nextOddM n := by
          rw [Function.iterate_succ_apply, stepM_odd hn, ← hmul, iterate_halveM]
        rw [Function.iterate_add_apply, hstep] at ht ⊢
        obtain ⟨j, hj, _⟩ := ih r (by omega) (nextOddM n) (nextOddM_odd hn) ht
        refine ⟨j + 1, ?_, fun _ => Nat.succ_pos j⟩
        rw [hj, Function.iterate_succ_apply]

/-- **The equivalence.** The mirror conjecture in our terms holds exactly when the mirror
step brings no number back to itself outside the three known cycles. -/
theorem noOtherCycleM_iff_mirrorConjecture : NoOtherCycleM ↔ MirrorConjecture := by
  constructor
  · intro H k a n hk ha hc
    obtain ⟨x, h0, hkk, hch⟩ := hc.chain
    have hret : x k = x 0 := hkk.trans h0.symm
    have hodd := hch.odd ha hk
    have hper : stepM^[k + lift a k] (x 0) = x 0 := by
      have h1 := hch.step_iterate ha k le_rfl
      rw [hret] at h1
      exact h1
    rw [← h0]
    exact H (x 0) (k + lift a k) (by omega) (by omega) hper
  · intro H n t hn ht h
    obtain ⟨s, hs⟩ := exists_odd_iterateM n hn
    have hper : Function.IsPeriodicPt stepM t n := h
    have hpo : stepM^[t] (stepM^[s] n) = stepM^[s] n := hper.apply_iterate s
    obtain ⟨k, hk, hk0⟩ := odd_returnM t (stepM^[s] n) hs (by rw [hpo]; exact hs)
    rw [hpo] at hk
    have hc := nextOddM_closes hs hk.symm
    have ha : ∀ i, i < k → 1 ≤ halvingsM (nextOddM^[i] (stepM^[s] n)) := fun i _ =>
      one_le_halvingsM (iterate_nextOddM_odd hs i)
    exact periodic_of_reaches_knownM ht h (H k _ _ (hk0 ht) ha hc)

/-! ## The same circle, tempered -/

private theorem link_logM {a x x' : ℕ} (h : 2 ^ a * x' + 1 = 3 * x) (hx : 0 < x)
    (hx' : 0 < x') :
    P + logb 2 (1 - 1 / (3 * (x : ℝ))) = (a : ℝ) - 1 + logb 2 x' - logb 2 x := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hxr' : (0 : ℝ) < x' := by exact_mod_cast hx'
  have hR : (2 : ℝ) ^ a * x' + 1 = 3 * x := by exact_mod_cast h
  have hR' : (2 : ℝ) ^ a * x' = 3 * x - 1 := by linarith
  have h2a : (2 : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3x : (3 : ℝ) * x ≠ 0 := mul_ne_zero (by norm_num) hxr.ne'
  have e1 : (1 : ℝ) - 1 / (3 * x) = 2 ^ a * x' / (3 * x) := by
    rw [hR']; field_simp
  have e2 : logb 2 ((2 : ℝ) ^ a * x' / (3 * x)) = a + logb 2 x' - (logb 2 3 + logb 2 x) := by
    rw [logb_div (mul_ne_zero h2a hxr'.ne') h3x, logb_mul h2a hxr'.ne',
      logb_mul (by norm_num) hxr.ne', logb_pow, logb_self_eq_one (by norm_num)]
    ring
  have e3 : P = logb 2 3 - 1 := by
    unfold P
    rw [logb_div (by norm_num) (by norm_num), logb_self_eq_one (by norm_num)]
  rw [e1, e2, e3]
  ring

private theorem ChainM.tempered_upto {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (hx : ∀ j, j ≤ k → 0 < x j) : ∀ j, j ≤ k →
    ∑ i ∈ range j, (P + logb 2 (1 - 1 / (3 * (x i : ℝ)))) =
      (lift a j : ℝ) - j + logb 2 (x j) - logb 2 (x 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [sum_range_succ, ih (by omega),
      link_logM (h j (by omega)) (hx j (by omega)) (hx (j + 1) hj), lift_succ]
    push_cast
    ring

theorem ChainM.pos {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (ha : ∀ i, i < k → 1 ≤ a i)
    (hk : 0 < k) (hc : x k = x 0) : ∀ j, j ≤ k → 0 < x j := by
  intro j hj
  rcases Nat.lt_or_ge j k with h1 | h1
  · have := h.odd ha h1
    omega
  · have e : j = k := by omega
    have := h.odd ha hk
    rw [e, hc]
    omega

/-- **A mirror cycle is a circle of tempered 5ths that closes.** Each 5th is a pure 5th `P`
narrowed by the one beat that the step takes away at its member `x`, and the `k` of them
add up to exactly `m - k` octaves. -/
theorem ChainM.tempered {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) :
    ∑ j ∈ range k, (P + logb 2 (1 - 1 / (3 * (x j : ℝ)))) = (lift a k : ℝ) - k := by
  rw [h.tempered_upto (h.pos ha hk hc) k le_rfl, hc]
  ring

/-- The narrowing at a member is negative, and no more than the narrowing at a lower
bound `B`, no less than at an upper bound `U`. -/
private theorem narrowing {x B U : ℕ} (hB : 0 < B) (hBx : B ≤ x) (hxU : x ≤ U) :
    logb 2 (1 - 1 / (3 * (x : ℝ))) < 0 ∧
      logb 2 (1 - 1 / (3 * (B : ℝ))) ≤ logb 2 (1 - 1 / (3 * (x : ℝ))) ∧
      logb 2 (1 - 1 / (3 * (x : ℝ))) ≤ logb 2 (1 - 1 / (3 * (U : ℝ))) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBx' : (B : ℝ) ≤ x := by exact_mod_cast hBx
  have hxU' : (x : ℝ) ≤ U := by exact_mod_cast hxU
  have h1 : 1 / (3 * (B : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 1 / (3 * (x : ℝ)) ≤ 1 / (3 * (B : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 1 / (3 * (U : ℝ)) ≤ 1 / (3 * (x : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : (0 : ℝ) < 1 / (3 * (U : ℝ)) := by
    have : (0 : ℝ) < U := by linarith
    positivity
  exact ⟨logb_neg (by norm_num) (by linarith) (by linarith),
    logb_le_logb_of_le (by norm_num) (by linarith) (by linarith),
    logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)⟩

/-- **The comma a mirror cycle must temper out.** The `k` pure 5ths overshoot the `m - k`
octaves, and by no more than `k` times the narrowing at `B`, if no member is below `B`. -/
theorem ChainM.comma_bounds {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) {B : ℕ} (hB : 0 < B)
    (hx : ∀ j, j < k → B ≤ x j) :
    (lift a k : ℝ) - k < k * P ∧
      k * (P + logb 2 (1 - 1 / (3 * (B : ℝ)))) ≤ (lift a k : ℝ) - k := by
  rw [← h.tempered ha hk hc]
  constructor
  · have e : (k : ℝ) * P = ∑ _j ∈ range k, P := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [e]
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj => by
      have := (narrowing hB (hx j (mem_range.mp hj)) le_rfl).1
      linarith
  · have e : (k : ℝ) * (P + logb 2 (1 - 1 / (3 * (B : ℝ)))) =
        ∑ _j ∈ range k, (P + logb 2 (1 - 1 / (3 * (B : ℝ)))) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [e]
    exact sum_le_sum fun j hj => by
      have := (narrowing hB (hx j (mem_range.mp hj)) le_rfl).2.1
      linarith

/-- If no member is above `U`, the octaves are at most the `k` 5ths each narrowed by one
beat at `U`. -/
theorem ChainM.comma_of_le {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) {U : ℕ}
    (hx : ∀ j, j < k → x j ≤ U) :
    (lift a k : ℝ) - k ≤ k * (P + logb 2 (1 - 1 / (3 * (U : ℝ)))) := by
  rw [← h.tempered ha hk hc]
  have e : (k : ℝ) * (P + logb 2 (1 - 1 / (3 * (U : ℝ)))) =
      ∑ _j ∈ range k, (P + logb 2 (1 - 1 / (3 * (U : ℝ)))) := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [e]
  exact sum_le_sum fun j hj => by
    have hj' := mem_range.mp hj
    have hpos := h.pos ha hk hc j hj'.le
    have := (narrowing hpos le_rfl (hx j hj')).2.2
    linarith

/-! ## Which circles could close over: comma space -/

/-- A 5th narrowed by one beat at `B` is the ratio `(3B - 1) / (2B)`. -/
private theorem narrowed_eq {B : ℕ} (hB : 0 < B) :
    P + logb 2 (1 - 1 / (3 * (B : ℝ))) = logb 2 ((3 * (B : ℝ) - 1) / (2 * B)) ∧
      (0 : ℝ) < (3 * (B : ℝ) - 1) / (2 * B) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : 1 / (3 * (B : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : (0 : ℝ) < 1 - 1 / (3 * (B : ℝ)) := by linarith
  have hy : (0 : ℝ) < (3 * (B : ℝ) - 1) / (2 * B) := div_pos (by linarith) (by linarith)
  refine ⟨?_, hy⟩
  unfold P
  rw [← logb_mul (x := (3 : ℝ) / 2) (y := 1 - 1 / (3 * (B : ℝ))) (by norm_num) hpos.ne']
  congr 1
  have hB0 : (B : ℝ) ≠ 0 := by linarith
  field_simp

private theorem cast_three_mul_sub_one {B : ℕ} (hB : 0 < B) :
    ((3 * B - 1 : ℕ) : ℝ) = 3 * (B : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- `m` 5ths, each narrowed by one beat at `B`, still overshoot `d` octaves: the same thing
as a comparison of whole numbers. -/
theorem narrowed_over {m d B : ℕ} (hB : 0 < B)
    (h : 2 ^ (d + m) * B ^ m < (3 * B - 1) ^ m) :
    (d : ℝ) < m * (P + logb 2 (1 - 1 / (3 * (B : ℝ)))) := by
  obtain ⟨e, hy⟩ := narrowed_eq hB
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hr : (2 : ℝ) ^ (d + m) * (B : ℝ) ^ m < ((3 * B - 1 : ℕ) : ℝ) ^ m := by
    exact_mod_cast h
  rw [cast_three_mul_sub_one hB] at hr
  have hgt : (2 : ℝ) ^ d < ((3 * (B : ℝ) - 1) / (2 * B)) ^ m := by
    rw [div_pow, lt_div_iff₀ (by positivity), mul_pow, ← mul_assoc, ← pow_add]
    exact hr
  rw [e, ← logb_pow]
  calc (d : ℝ) = logb 2 (2 ^ d) := by
        rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]
    _ < logb 2 (((3 * (B : ℝ) - 1) / (2 * B)) ^ m) :=
        logb_lt_logb (by norm_num) (by positivity) hgt

/-- `k` 5ths, each narrowed by one beat at `U`, fall short of `D` octaves: the same thing
as a comparison of whole numbers. -/
theorem narrowed_short {k D U : ℕ} (hU : 0 < U)
    (h : (3 * U - 1) ^ k < 2 ^ (D + k) * U ^ k) :
    (k : ℝ) * (P + logb 2 (1 - 1 / (3 * (U : ℝ)))) < D := by
  obtain ⟨e, hy⟩ := narrowed_eq hU
  have hUr : (0 : ℝ) < U := by exact_mod_cast hU
  have hr : ((3 * U - 1 : ℕ) : ℝ) ^ k < (2 : ℝ) ^ (D + k) * (U : ℝ) ^ k := by
    exact_mod_cast h
  rw [cast_three_mul_sub_one hU] at hr
  have hlt : ((3 * (U : ℝ) - 1) / (2 * U)) ^ k < (2 : ℝ) ^ D := by
    rw [div_pow, div_lt_iff₀ (by positivity), mul_pow, ← mul_assoc, ← pow_add]
    exact hr
  rw [e, ← logb_pow]
  calc logb 2 (((3 * (U : ℝ) - 1) / (2 * U)) ^ k) < logb 2 (2 ^ D) :=
        logb_lt_logb (by norm_num) (pow_pos hy k) hlt
    _ = D := by rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]

/-- **A mirror cycle with no low member lies past the next circle of comma space.** Take a
state of comma space: `m` 5ths just over `d` octaves, `m'` just under `d'`, and the circle
`N = m + m'`. If the `m` 5ths still overshoot when each is narrowed by one beat at `B`,
then a mirror cycle with no member below `B` has at least `N` links. -/
theorem ChainM.past_circle {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hk : 0 < k) (hc : x k = x 0) {B : ℕ} (hB : 0 < B)
    (hx : ∀ j, j < k → B ≤ x j) {N D m d m' d' : ℕ} (hts : TwoStep P N D m d m' d')
    (hw : 2 ^ (d + m) * B ^ m < (3 * B - 1) ^ m) : N ≤ k := by
  obtain ⟨hhi, hlo⟩ := h.comma_bounds ha hk hc hB hx
  have hw' := narrowed_over (d := d) hB hw
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hts.hm
  have hmr' : (0 : ℝ) < m' := by exact_mod_cast hts.hm'
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le (le_lift ha)
  have hEr : (lift a k : ℝ) - k = E := by rw [hE]; push_cast; ring
  rw [hEr] at hlo hhi
  have h1 : d * k < m * E := by
    have h3 : (d : ℝ) * k < m * E := by
      calc (d : ℝ) * k < m * (P + logb 2 (1 - 1 / (3 * (B : ℝ)))) * k :=
            mul_lt_mul_of_pos_right hw' hkr
        _ = m * (k * (P + logb 2 (1 - 1 / (3 * (B : ℝ))))) := by ring
        _ ≤ m * E := mul_le_mul_of_nonneg_left hlo hmr.le
    exact_mod_cast h3
  have h2 : E * m' < k * d' := by
    have h3 : (E : ℝ) * m' < k * d' := by
      calc (E : ℝ) * m' < k * P * m' := mul_lt_mul_of_pos_right hhi hmr'
        _ = k * (m' * P) := by ring
        _ < k * d' := mul_lt_mul_of_pos_left hts.below hkr
    exact_mod_cast h3
  have hu : m * d' = d * m' + 1 := by
    have h3 := hts.hu
    rw [hts.hN, hts.hD] at h3
    nlinarith [h3]
  rw [hts.hN]
  exact between_bracket hu h1 h2

/-! ## Checking the low starts -/

/-- Every positive start below `B` falls into one of the three known cycles. -/
def ChecksToM (B : ℕ) : Prop := ∀ n, 0 < n → n < B → ∃ t, stepM^[t] n ∈ knownM

/-- With every start below `B` falling into a known cycle, a mirror chain that returns to
its start either starts in one or has no member below `B`. -/
theorem ChainM.known_or_ge {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x)
    (ha : ∀ i, i < k → 1 ≤ a i) (hc : x k = x 0) {B : ℕ} (hcheck : ChecksToM B) :
    x 0 ∈ knownM ∨ ∀ j, j < k → B ≤ x j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, j, hj, hlt⟩ := hcon
  have hoddj := h.odd ha hj
  obtain ⟨r, hr⟩ := hcheck (x j) (by omega) hlt
  have hper : stepM^[k + lift a k] (x 0) = x 0 := by
    have h2 := h.step_iterate ha k le_rfl
    rw [hc] at h2
    exact h2
  have hreach : stepM^[r + (j + lift a j)] (x 0) ∈ knownM := by
    rw [Function.iterate_add_apply, h.step_iterate ha j hj.le]
    exact hr
  exact h1 (periodic_of_reaches_knownM (by omega) hper hreach)

/-- **A circle that closes over closes on a known member, or it is long.** If every start
below `B` falls into a known cycle, and the `m` 5ths of a state of comma space still
overshoot when each is narrowed by one beat at `B`, then a circle that closes over closes
on a member of a known cycle or has at least `N = m + m'` links. -/
theorem ClosesOver.known_or_long {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hc : ClosesOver k a n)
    (hk : 0 < k) (ha : ∀ i, i < k → 1 ≤ a i) {B : ℕ} (hB : 0 < B) (hcheck : ChecksToM B)
    {N D m d m' d' : ℕ} (hts : TwoStep P N D m d m' d')
    (hw : 2 ^ (d + m) * B ^ m < (3 * B - 1) ^ m) : n ∈ knownM ∨ N ≤ k := by
  obtain ⟨x, h0, hkk, hch⟩ := hc.chain
  have hret : x k = x 0 := hkk.trans h0.symm
  rcases hch.known_or_ge ha hret hcheck with h1 | hge
  · exact Or.inl (h0 ▸ h1)
  · exact Or.inr (hch.past_circle ha hk hret hB hge hts hw)

/-- The mirror conjecture for circles of fewer than `N` links. -/
def MirrorConjectureBelow (N : ℕ) : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℕ) (n : ℕ), 0 < k → k < N → (∀ i, i < k → 1 ≤ a i) →
    ClosesOver k a n → n ∈ knownM

theorem mirrorConjecture_iff_below : MirrorConjecture ↔ ∀ N, MirrorConjectureBelow N :=
  ⟨fun H _ k a n hk _ ha hc => H k a n hk ha hc,
    fun H k a n hk ha hc => H (k + 1) k a n hk (Nat.lt_succ_self k) ha hc⟩

/-- **The mirror conjecture below a circle of comma space**, from a check of the low
starts. -/
theorem mirrorConjectureBelow_of_checks {B : ℕ} (hB : 0 < B) (hcheck : ChecksToM B)
    {N D m d m' d' : ℕ} (hts : TwoStep P N D m d m' d')
    (hw : 2 ^ (d + m) * B ^ m < (3 * B - 1) ^ m) : MirrorConjectureBelow N := by
  intro k a n hk hkN ha hc
  rcases hc.known_or_long hk ha hB hcheck hts hw with h | h
  · exact h
  · omega

/-- **The same in terms of the step.** An odd number outside the known cycles that comes
back to itself does so after at least `N` odd mirror steps. -/
theorem odd_cycle_longM {B : ℕ} (hB : 0 < B) (hcheck : ChecksToM B) {N D m d m' d' : ℕ}
    (hts : TwoStep P N D m d m' d') (hw : 2 ^ (d + m) * B ^ m < (3 * B - 1) ^ m)
    {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ∉ knownM) (hk : 0 < k) (h : nextOddM^[k] o = o) :
    N ≤ k := by
  have hc := nextOddM_closes ho h
  have ha : ∀ i, i < k → 1 ≤ halvingsM (nextOddM^[i] o) := fun i _ =>
    one_le_halvingsM (iterate_nextOddM_odd ho i)
  rcases hc.known_or_long hk ha hB hcheck hts hw with h4 | h4
  · exact absurd h4 ho1
  · exact h4

/-- Within `f` mirror steps from `n` the orbit goes below `n₀`. -/
def dropsWithinM : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n₀, n => decide (stepM n < n₀) || dropsWithinM f n₀ (stepM n)

theorem dropsWithinM_spec : ∀ f n₀ n : ℕ, dropsWithinM f n₀ n = true →
    ∃ t, stepM^[t] n < n₀ := by
  intro f
  induction f with
  | zero => intro n₀ n h; simp [dropsWithinM] at h
  | succ f ih =>
    intro n₀ n h
    rw [dropsWithinM, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨1, h⟩
    · obtain ⟨t, ht⟩ := ih n₀ (stepM n) h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

/-- Each start from `lo + c` down to `lo + 1` is 1, 5 or 17, or drops below itself within
`f` mirror steps. Counting down keeps every start a plain numeral for the kernel. -/
def checkRangeM (f lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 =>
    (decide (lo + (c + 1) = 1 ∨ lo + (c + 1) = 5 ∨ lo + (c + 1) = 17) ||
        dropsWithinM f (lo + (c + 1)) (lo + (c + 1))) &&
      checkRangeM f lo c

theorem checkRangeM_spec (f lo : ℕ) : ∀ c : ℕ, checkRangeM f lo c = true →
    ∀ n, lo < n → n ≤ lo + c → (n = 1 ∨ n = 5 ∨ n = 17) ∨ dropsWithinM f n n = true := by
  intro c
  induction c with
  | zero => intro _ n hn hle; omega
  | succ c ih =>
    intro h n hn hle
    rw [checkRangeM, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge n (lo + (c + 1)) with h1 | h1
    · exact ih h.2 n hn (by omega)
    · have e : n = lo + (c + 1) := by omega
      rw [e]
      exact h.1

/-- No positive start is below 1. -/
theorem checksToM_one : ChecksToM 1 := fun n hn hlt => by omega

/-- **Extending a check.** If every start up to `lo` falls into a known cycle, and each of
the next `c` is 1, 5 or 17 or drops below itself, then every start up to `lo + c` falls
into a known cycle. The check is made in ranges so that each stays small for the kernel. -/
theorem ChecksToM.extend {f lo c : ℕ} (h0 : ChecksToM (lo + 1))
    (h : checkRangeM f lo c = true) : ChecksToM (lo + c + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hlt
    rcases Nat.lt_or_ge lo n with h1 | h1
    · rcases checkRangeM_spec f lo c h n h1 (by omega) with (rfl | rfl | rfl) | hd
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · obtain ⟨t, ht⟩ := dropsWithinM_spec f n n hd
        obtain ⟨t', ht'⟩ := ih (stepM^[t] n) ht (iterateM_pos hn t) (by omega)
        exact ⟨t' + t, by rw [Function.iterate_add_apply]; exact ht'⟩
    · exact h0 n hn (by omega)

/-! ### The circles 53, 359, 665 and 15601 -/

/-- Every start below 296 falls into a known cycle, checked by the kernel. -/
theorem checksToM_296 : ChecksToM 296 :=
  checksToM_one.extend (f := 300) (lo := 0) (c := 295) (by decide +kernel)

/-- Every start below 8461 falls into a known cycle, checked by the kernel. -/
theorem checksToM_8461 : ChecksToM 8461 :=
  checksToM_296.extend (f := 300) (lo := 295) (c := 8165) (by decide +kernel)

private theorem checksToM_36461 : ChecksToM 36461 :=
  checksToM_8461.extend (f := 300) (lo := 8460) (c := 28000) (by decide +kernel)

private theorem checksToM_64461 : ChecksToM 64461 :=
  checksToM_36461.extend (f := 300) (lo := 36460) (c := 28000) (by decide +kernel)

private theorem checksToM_92461 : ChecksToM 92461 :=
  checksToM_64461.extend (f := 300) (lo := 64460) (c := 28000) (by decide +kernel)

/-- Every start below 112270 falls into a known cycle, checked by the kernel in four
ranges. -/
theorem checksToM_112270 : ChecksToM 112270 :=
  checksToM_92461.extend (f := 300) (lo := 92460) (c := 19809) (by decide +kernel)

/-- **The mirror conjecture holds for circles of fewer than 53 links.** -/
theorem mirrorConjectureBelow_53 : MirrorConjectureBelow 53 :=
  mirrorConjectureBelow_of_checks (by norm_num) checksToM_296 twoStep_53 (by norm_num)

/-- **The mirror conjecture holds for circles of fewer than 359 links.** -/
theorem mirrorConjectureBelow_359 : MirrorConjectureBelow 359 :=
  mirrorConjectureBelow_of_checks (by norm_num) checksToM_8461 twoStep_359 (by norm_num)

set_option exponentiation.threshold 2000 in
/-- **The mirror conjecture holds for circles of fewer than 665 links.** -/
theorem mirrorConjectureBelow_665 : MirrorConjectureBelow 665 :=
  mirrorConjectureBelow_of_checks (by norm_num) checksToM_112270 twoStep_665 (by norm_num)

set_option exponentiation.threshold 2000 in
/-- **A cycle of `3n - 1` other than the three known has at least 665 odd steps.** -/
theorem odd_cycle_ge_665 {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ∉ knownM) (hk : 0 < k)
    (h : nextOddM^[k] o = o) : 665 ≤ k :=
  odd_cycle_longM (by norm_num) checksToM_112270 twoStep_665 (by norm_num) ho ho1 hk h

set_option exponentiation.threshold 2000 in
/-- If every start below 5,077,797 falls into a known cycle, the mirror conjecture holds
for circles of fewer than 15,601 links. That check is not made here. -/
theorem mirrorConjectureBelow_15601 (hcheck : ChecksToM 5077797) :
    MirrorConjectureBelow 15601 :=
  mirrorConjectureBelow_of_checks (by norm_num) hcheck twoStep_15601 (by norm_num)

/-! ## Our circles do not close -/

/-- A circle that closes over on a member of the known cycles has no member above 91, so
each of its 5ths is narrowed by at least one beat at 91. If `k` 5ths narrowed that much
fall short of `D` octaves, the circle spans fewer than `D`. -/
theorem ClosesOver.lift_lt_of_known {k : ℕ} {a : ℕ → ℕ} {n : ℕ} (hc : ClosesOver k a n)
    (hk : 0 < k) (ha : ∀ i, i < k → 1 ≤ a i) (hn : n ∈ knownM) {D : ℕ}
    (hD : 272 ^ k < 2 ^ (D + k) * 91 ^ k) : lift a k < k + D := by
  obtain ⟨x, h0, hkk, hch⟩ := hc.chain
  have hret : x k = x 0 := hkk.trans h0.symm
  have hx : ∀ j, j < k → x j ≤ 91 := by
    intro j hj
    have hmem : x j ∈ knownM := by
      rw [← hch.step_iterate ha j hj.le]
      exact iterate_mem_knownM (h0 ▸ hn) _
    exact knownM_odd_le _ hmem (hch.odd ha hj)
  have h1 := hch.comma_of_le ha hk hret hx
  have h2 := narrowed_short (k := k) (D := D) (U := 91) (by norm_num) hD
  have h3 : (lift a k : ℝ) < k + D := by
    have h4 : ((91 : ℕ) : ℝ) = 91 := by norm_num
    rw [h4] at h1 h2
    linarith
  exact_mod_cast h3

/-- **No circle of twelve 5ths over seven octaves closes over**: beats do not temper out
the Pythagorean comma. -/
theorem no_circle_12 {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, i < 12 → 1 ≤ a i)
    (hl : lift a 12 = 12 + 7) : ¬ClosesOver 12 a n := by
  intro hc
  have hn := mirrorConjectureBelow_53 12 a n (by norm_num) (by norm_num) ha hc
  have h := hc.lift_lt_of_known (by norm_num) ha hn (D := 7) (by norm_num)
  omega

/-- **No circle of 53 5ths over 31 octaves closes over**: beats do not temper out
Mercator's comma. -/
theorem no_circle_53 {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, i < 53 → 1 ≤ a i)
    (hl : lift a 53 = 53 + 31) : ¬ClosesOver 53 a n := by
  intro hc
  have hn := mirrorConjectureBelow_359 53 a n (by norm_num) (by norm_num) ha hc
  have h := hc.lift_lt_of_known (by norm_num) ha hn (D := 31) (by norm_num)
  omega

set_option exponentiation.threshold 2000 in
/-- **No circle of 359 5ths over 210 octaves closes over.** -/
theorem no_circle_359 {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, i < 359 → 1 ≤ a i)
    (hl : lift a 359 = 359 + 210) : ¬ClosesOver 359 a n := by
  intro hc
  have hn := mirrorConjectureBelow_665 359 a n (by norm_num) (by norm_num) ha hc
  have h := hc.lift_lt_of_known (by norm_num) ha hn (D := 210) (by norm_num)
  omega

end Collatz

end TuningLean
