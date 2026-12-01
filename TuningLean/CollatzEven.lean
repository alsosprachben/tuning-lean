import Mathlib
import TuningLean.CollatzMirror

/-!
# The evenly spaced circle bounds every cycle

Among the circles of `k` links that total `m`, one is special: the circle whose powers of 2
grow as evenly as whole numbers allow, note `i` having `⌊i m / k⌋` (`evenLinks`,
`evenSum`). This is the circle of `k` 5ths tuned inside a single octave. For a circle of
comma space it is the circle that `TwoStep.lean` generates: note `i` is `i` pure 5ths down,
raised `⌊i α⌋` octaves to stay in the octave, where `α = log₂(3/2)` (`even_lift_eq`,
`even_lift_twoStep`).

**The bound.** Every circle can be started at a link from which no note has a higher power
of 2 than the evenly spaced circle's (`exists_rot_le`), so its notes then add up to no
more than the evenly spaced circle's (`noteSum_le_evenSum`). For a cycle this says:

* `Chain.exists_low`, `ChainM.exists_low`: some member of a cycle, times the beat number,
  is at most the sum of the notes of the evenly spaced circle.
* `Chain.beat_le`, `ChainM.beat_le`: so if no member is below `B`, then `B` times the beat
  number is at most that sum.
* `Chain.exists_lt`, `ChainM.exists_lt`: and a cycle has a member below any `U` whose
  product with the beat number exceeds that sum.

This is the bound of Halbeisen and Hungerbühler (1997). It is sharper than counting one
beat at the lowest member for every 5th (`Chain.comma_bounds`), by a factor of about
`1 / (2 ln 2) ≈ 0.72`, because the members of the evenly spaced circle are spread over an
octave.

**For particular circles.**

* `circle_12_member`: a circle of twelve 5ths over seven octaves that closed over would
  have a member below 220 (there is none: `no_circle_12`).
* `circle_306_member`: a circle of 306 5ths over 179 octaves that closes has a member
  below 72,059.
* `circle_665_member`: a circle of 665 5ths over 389 octaves that closes over has a member
  below 3,664,766. This is the first of our circles that `CollatzMirror.lean` leaves open.
-/

open Real Finset

namespace TuningLean

namespace Collatz

/-! ## The evenly spaced circle -/

/-- The sum of the notes of the **evenly spaced circle** of `k` links that total `m`: note
`i` has the power of 2 `⌊i m / k⌋`. -/
def evenSum (k m : ℕ) : ℕ := ∑ i ∈ range k, 3 ^ (k - 1 - i) * 2 ^ (i * m / k)

/-- The links of the evenly spaced circle. -/
def evenLinks (k m : ℕ) (i : ℕ) : ℕ := (i + 1) * m / k - i * m / k

theorem lift_evenLinks (k m i : ℕ) : lift (evenLinks k m) i = i * m / k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [lift_succ, ih, evenLinks]
    have h : i * m / k ≤ (i + 1) * m / k :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.le_succ i))
    generalize i * m / k = u at h ⊢
    generalize (i + 1) * m / k = v at h ⊢
    omega

/-- `evenSum` is the sum of the notes of the circle with the evenly spaced links. -/
theorem noteSum_evenLinks (k m : ℕ) : noteSum (evenLinks k m) k = evenSum k m := by
  rw [noteSum_eq_sum, evenSum]
  refine sum_congr rfl fun i _ => ?_
  rw [note, lift_evenLinks]

/-- **The evenly spaced circle is the circle tuned inside one octave.** With `k` 5ths over
`D` octaves, its links total `k + D`, and note `i` has the power of 2 `i + ⌊i D / k⌋`: it is
`i` pure 5ths down, raised `⌊i D / k⌋` octaves. -/
theorem even_lift_eq {k : ℕ} (hk : 0 < k) (D i : ℕ) : i * (k + D) / k = i + i * D / k := by
  rw [show i * (k + D) = i * D + i * k by ring, Nat.add_mul_div_right _ _ hk, add_comm]

/-- For a circle of comma space, those octaves are the octaves of the `i`th 5th, `⌊i α⌋`:
the count that `TwoStep.lean` steps through when it generates the circle. -/
theorem even_lift_twoStep {α : ℝ} {N D m d m' d' : ℕ} (h : TwoStep α N D m d m' d') {i : ℕ}
    (hi : i < N) : ((i * (N + D) / N : ℕ) : ℤ) = i + ⌊(i : ℝ) * α⌋ := by
  have hN : 0 < N := by have := h.hN; have := h.hm; omega
  rw [even_lift_eq hN, h.floor_eq hi]
  push_cast
  ring

/-! ## Starting a circle at another link -/

/-- The links read round and round. -/
def wrap (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := a (i % k)

/-- The circle started at its `r`th link. -/
def rot (k r : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := a ((r + i) % k)

theorem lift_shift (a : ℕ → ℕ) (r i : ℕ) :
    lift a (r + i) = lift a r + lift (fun i => a (r + i)) i := by
  unfold lift
  exact sum_range_add a r i

theorem lift_wrap_of_le {k : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i ≤ k) :
    lift (wrap k a) i = lift a i := by
  unfold lift
  refine sum_congr rfl fun j hj => ?_
  rw [wrap, Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hj) hi)]

/-- Once round the circle adds the total of its links. -/
theorem lift_wrap_add {k : ℕ} (a : ℕ → ℕ) (s : ℕ) :
    lift (wrap k a) (s + k) = lift (wrap k a) s + lift a k := by
  have e : lift (fun i => wrap k a (k + i)) s = lift (wrap k a) s := by
    unfold lift
    refine sum_congr rfl fun j _ => ?_
    simp [wrap]
  rw [add_comm s k, lift_shift, lift_wrap_of_le a le_rfl, e, add_comm]

theorem lift_rot {k : ℕ} (a : ℕ → ℕ) (r i : ℕ) :
    lift (wrap k a) (r + i) = lift (wrap k a) r + lift (rot k r a) i :=
  lift_shift (wrap k a) r i

/-- Started anywhere, the links still total the same. -/
theorem lift_rot_period {k : ℕ} (a : ℕ → ℕ) (r : ℕ) : lift (rot k r a) k = lift a k := by
  have h1 := lift_rot (k := k) a r k
  rw [lift_wrap_add] at h1
  exact (Nat.add_left_cancel h1).symm

/-- **Every circle has a start from which no note has a higher power of 2 than the evenly
spaced circle's.** Start where the lift is furthest ahead of the even line. -/
theorem exists_rot_le {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) :
    ∃ r, r < k ∧ ∀ i, lift (rot k r a) i * k ≤ i * lift a k := by
  let b : ℕ → ℤ := fun s => (k : ℤ) * lift (wrap k a) s - s * lift a k
  have hper : ∀ s, b (s + k) = b s := by
    intro s
    simp only [b]
    rw [lift_wrap_add]
    push_cast
    ring
  have hmul : ∀ q t, b (t + k * q) = b t := by
    intro q
    induction q with
    | zero => intro t; simp
    | succ q ih =>
      intro t
      rw [show t + k * (q + 1) = (t + k * q) + k by ring, hper, ih]
  have hmod : ∀ s, b s = b (s % k) := by
    intro s
    conv_lhs => rw [← Nat.mod_add_div s k]
    exact hmul _ _
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range k) b ⟨0, mem_range.mpr hk⟩
  have hall : ∀ s, b s ≤ b r := fun s => by
    rw [hmod s]
    exact hmax _ (mem_range.mpr (Nat.mod_lt s hk))
  refine ⟨r, mem_range.mp hr, fun i => ?_⟩
  have h1 := hall (r + i)
  simp only [b] at h1
  rw [lift_rot] at h1
  push_cast at h1
  have h3 : ((lift (rot k r a) i * k : ℕ) : ℤ) ≤ ((i * lift a k : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h3

/-- A circle whose notes have no higher powers of 2 than the evenly spaced circle's has
notes that add up to no more. -/
theorem noteSum_le_evenSum {k : ℕ} (hk : 0 < k) {c : ℕ → ℕ} {m : ℕ}
    (h : ∀ i, lift c i * k ≤ i * m) : noteSum c k ≤ evenSum k m := by
  rw [noteSum_eq_sum, evenSum]
  refine sum_le_sum fun i _ => ?_
  rw [note]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by norm_num) ((Nat.le_div_iff_mul_le hk).mpr (h i)))

private theorem succ_mod {k : ℕ} (j : ℕ) : (j + 1) % k = (j % k + 1) % k := by
  conv_lhs => rw [← Nat.mod_add_div j k]
  rw [show j % k + k * (j / k) + 1 = (j % k + 1) + k * (j / k) by ring,
    Nat.add_mul_mod_self_left]

/-! ## The bound, for circles that fall short -/

/-- A chain that returns to its start goes on round and round. -/
theorem Chain.around {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : 0 < k)
    (hc : x k = x 0) (j : ℕ) : 2 ^ a (j % k) * x ((j + 1) % k) = 3 * x (j % k) + 1 := by
  have hlt := Nat.mod_lt j hk
  have h1 := h (j % k) hlt
  rcases Nat.lt_or_ge (j % k + 1) k with h2 | h2
  · rw [succ_mod, Nat.mod_eq_of_lt h2]
    exact h1
  · have e : j % k + 1 = k := by omega
    rw [e] at h1
    rw [succ_mod, e, Nat.mod_self, ← hc]
    exact h1

/-- A chain that returns to its start can be started at any member. -/
theorem Chain.rotate {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : 0 < k) (hc : x k = x 0)
    (r : ℕ) : Chain k (rot k r a) (rot k r x) := by
  intro i _
  change 2 ^ a ((r + i) % k) * x ((r + i + 1) % k) = 3 * x ((r + i) % k) + 1
  exact h.around hk hc (r + i)

/-- **Some member of a cycle, times the beat number, is at most the sum of the notes of
the evenly spaced circle.** -/
theorem Chain.exists_low {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : 0 < k)
    (hc : x k = x 0) :
    ∃ j, j < k ∧ 2 ^ lift a k * x j ≤ 3 ^ k * x j + evenSum k (lift a k) := by
  obtain ⟨r, hr, hle⟩ := exists_rot_le hk a
  have hret : rot k r x k = rot k r x 0 := by simp [Collatz.rot]
  have hcl := (h.rotate hk hc r).closes hret
  have hx0 : rot k r x 0 = x r := by simp [Collatz.rot, Nat.mod_eq_of_lt hr]
  unfold Closes at hcl
  rw [lift_rot_period, hx0] at hcl
  refine ⟨r, hr, ?_⟩
  rw [hcl]
  exact Nat.add_le_add_left (noteSum_le_evenSum hk hle) _

/-- So if no member is below `B`, then `B` times the beat number is at most that sum. -/
theorem Chain.beat_le {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : 0 < k)
    (hc : x k = x 0) {B : ℕ} (hx : ∀ j, j < k → B ≤ x j) :
    2 ^ lift a k * B ≤ 3 ^ k * B + evenSum k (lift a k) := by
  obtain ⟨j, hj, hlow⟩ := h.exists_low hk hc
  have hB := hx j hj
  rcases le_total (3 ^ k) (2 ^ lift a k) with h1 | h1
  · obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le h1
    rw [hc'] at hlow ⊢
    have h2 : c * B ≤ c * x j := Nat.mul_le_mul_left c hB
    nlinarith [h2, hlow]
  · exact le_trans (Nat.mul_le_mul_right B h1) (Nat.le_add_right _ _)

/-- And a cycle has a member below any `U` whose product with the beat number exceeds the
sum of the notes of the evenly spaced circle. -/
theorem Chain.exists_lt {k : ℕ} {a x : ℕ → ℕ} (h : Chain k a x) (hk : 0 < k)
    (hc : x k = x 0) {U : ℕ} (hU : 3 ^ k * U + evenSum k (lift a k) < 2 ^ lift a k * U) :
    ∃ j, j < k ∧ x j < U := by
  by_contra hcon
  push Not at hcon
  have := h.beat_le hk hc hcon
  omega

/-! ## The bound, for circles that overshoot -/

theorem ChainM.around {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : 0 < k)
    (hc : x k = x 0) (j : ℕ) : 2 ^ a (j % k) * x ((j + 1) % k) + 1 = 3 * x (j % k) := by
  have hlt := Nat.mod_lt j hk
  have h1 := h (j % k) hlt
  rcases Nat.lt_or_ge (j % k + 1) k with h2 | h2
  · rw [succ_mod, Nat.mod_eq_of_lt h2]
    exact h1
  · have e : j % k + 1 = k := by omega
    rw [e] at h1
    rw [succ_mod, e, Nat.mod_self, ← hc]
    exact h1

theorem ChainM.rotate {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : 0 < k) (hc : x k = x 0)
    (r : ℕ) : ChainM k (rot k r a) (rot k r x) := by
  intro i _
  change 2 ^ a ((r + i) % k) * x ((r + i + 1) % k) + 1 = 3 * x ((r + i) % k)
  exact h.around hk hc (r + i)

/-- **Some member of a mirror cycle, times `3^k - 2^m`, is at most the sum of the notes of
the evenly spaced circle.** -/
theorem ChainM.exists_low {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : 0 < k)
    (hc : x k = x 0) :
    ∃ j, j < k ∧ 3 ^ k * x j ≤ 2 ^ lift a k * x j + evenSum k (lift a k) := by
  obtain ⟨r, hr, hle⟩ := exists_rot_le hk a
  have hret : rot k r x k = rot k r x 0 := by simp [Collatz.rot]
  have hcl := (h.rotate hk hc r).closes hret
  have hx0 : rot k r x 0 = x r := by simp [Collatz.rot, Nat.mod_eq_of_lt hr]
  unfold ClosesOver at hcl
  rw [lift_rot_period, hx0] at hcl
  refine ⟨r, hr, ?_⟩
  rw [hcl]
  exact Nat.add_le_add_left (noteSum_le_evenSum hk hle) _

theorem ChainM.beat_le {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : 0 < k)
    (hc : x k = x 0) {B : ℕ} (hx : ∀ j, j < k → B ≤ x j) :
    3 ^ k * B ≤ 2 ^ lift a k * B + evenSum k (lift a k) := by
  obtain ⟨j, hj, hlow⟩ := h.exists_low hk hc
  have hB := hx j hj
  rcases le_total (2 ^ lift a k) (3 ^ k) with h1 | h1
  · obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le h1
    rw [hc'] at hlow ⊢
    have h2 : c * B ≤ c * x j := Nat.mul_le_mul_left c hB
    nlinarith [h2, hlow]
  · exact le_trans (Nat.mul_le_mul_right B h1) (Nat.le_add_right _ _)

theorem ChainM.exists_lt {k : ℕ} {a x : ℕ → ℕ} (h : ChainM k a x) (hk : 0 < k)
    (hc : x k = x 0) {U : ℕ} (hU : 2 ^ lift a k * U + evenSum k (lift a k) < 3 ^ k * U) :
    ∃ j, j < k ∧ x j < U := by
  by_contra hcon
  push Not at hcon
  have := h.beat_le hk hc hcon
  omega

/-! ## Particular circles -/

/-- A circle of twelve 5ths over seven octaves that closed over would have a member below
220. -/
theorem circle_12_member {a x : ℕ → ℕ} (h : ChainM 12 a x) (hc : x 12 = x 0)
    (hl : lift a 12 = 12 + 7) : ∃ j, j < 12 ∧ x j < 220 :=
  h.exists_lt (by norm_num) hc (by rw [hl]; decide +kernel)

/-- **A circle of 306 5ths over 179 octaves that closes has a member below 72,059.** -/
theorem circle_306_member {a x : ℕ → ℕ} (h : Chain 306 a x) (hc : x 306 = x 0)
    (hl : lift a 306 = 306 + 179) : ∃ j, j < 306 ∧ x j < 72059 :=
  h.exists_lt (by norm_num) hc (by rw [hl]; decide +kernel)

/-- **A circle of 665 5ths over 389 octaves that closes over has a member below
3,664,766.** -/
theorem circle_665_member {a x : ℕ → ℕ} (h : ChainM 665 a x) (hc : x 665 = x 0)
    (hl : lift a 665 = 665 + 389) : ∃ j, j < 665 ∧ x j < 3664766 :=
  h.exists_lt (by norm_num) hc (by rw [hl]; decide +kernel)

end Collatz

end TuningLean
