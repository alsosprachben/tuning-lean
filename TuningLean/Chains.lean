import Mathlib
import TuningLean.EqualPythagorean

/-!
# Chains of fifths connected by octaves

The Clavitone method builds a fixed tuning from long chains of one interval, connected by
another. Number the keys `0, 1, 2, …`. With a fifth of 7 keys and an octave of 12, the
fifths form 7 parallel chains (the keys `≡ r (mod 7)`), and an octave connects chain `r`
to chain `r + 12 ≡ r + 5 (mod 7)`. In general, take a chain interval of `a` keys and a
connecting interval of `b` keys.

* `connected`: if `a` and `b` are coprime, `a`-chains connected by `b`-steps reach every
  key of any keyboard of at least `a + b - 1` keys. For fifths and octaves that is 18 keys
  (`keyboard_18`), and 17 are not enough (`not_connected_17`); an 88-key piano is spanned
  (`keyboard_88`).
* `conn_mod`, `not_connected`, `connected_iff`: conversely, steps never change a key's
  residue mod `gcd a b`, so chains that share a factor never connect: they span the
  keyboard exactly when coprime. Major thirds (4 keys) and octaves (12) split the keyboard
  into the four augmented triads (`thirds_mod`).
* `octave_const`, `octave_sum`: with pure chain intervals (every `a`-step of size `φ`),
  each connecting `b`-step has one size per chain, wherever it is played on the keyboard,
  and the `a` sizes add up to exactly `b φ`.
* `exists_tuning`: conversely, for coprime `a`, `b`, any `a` connector sizes adding up to
  `b φ` are realised by a tuning with pure chain intervals, unique given one note.
* For fifths and octaves (`octaves_sum_fifth`, `exists_tuning_fifth`,
  `equal_octaves_eq_stretch`): with pure fifths, the 7 octave sizes are free except that
  together they span exactly 12 pure fifths, so the Pythagorean comma is spread across 7
  octaves in any proportion; when the 7 are equal, each is the Equal Pythagorean octave.
* `connector_forced`, `pure_thirds_octave`: when `a` divides `b`, the connector is forced
  to `b / a` chain intervals. With pure 5/4 thirds, every octave is three thirds, 125/64,
  short of a pure octave by the lesser diesis 128/125.

Pitches are measured in octaves (base-2 logarithms of frequency).
-/

open Real Finset

namespace TuningLean

namespace Chains

/-! ## Spanning the keyboard -/

/-- One step up by `a` or by `b`, staying on a keyboard of `L` keys. -/
def Step (a b L : ℕ) (x y : ℕ) : Prop := (y = x + a ∨ y = x + b) ∧ y < L

/-- Keys connected by `a`-steps and `b`-steps, up or down, on a keyboard of `L` keys. -/
def Conn (a b L : ℕ) : ℕ → ℕ → Prop := Relation.EqvGen (Step a b L)

lemma conn_comm {a b L x y : ℕ} (h : Conn a b L x y) : Conn b a L x y := by
  induction h with
  | rel x y hs => exact Relation.EqvGen.rel _ _ ⟨hs.1.symm, hs.2⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma conn_one (b L : ℕ) : ∀ x < L, Conn 1 b L 0 x := by
  intro x hx
  induction x with
  | zero => exact Relation.EqvGen.refl _
  | succ x ih =>
    exact Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ⟨Or.inl rfl, hx⟩)

/-- Steps of `b - a` on the keyboard shortened by `a` are walks of `b` up and `a` down. -/
lemma conn_lift {a b L : ℕ} (hab : a ≤ b) {x y : ℕ} (h : Conn a (b - a) (L - a) x y) :
    Conn a b L x y := by
  induction h with
  | rel x y hs =>
    obtain ⟨hy | hy, hlt⟩ := hs
    · exact Relation.EqvGen.rel _ _ ⟨Or.inl hy, by omega⟩
    · exact Relation.EqvGen.trans _ (x + b) _
        (Relation.EqvGen.rel _ _ ⟨Or.inr rfl, by omega⟩)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨Or.inl (by omega), by omega⟩))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Coprime chains span the keyboard.** If `a` and `b` are coprime, every key of a
keyboard of at least `a + b - 1` keys is reached from key 0 by `a`-steps and `b`-steps. -/
theorem connected (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hL : a + b ≤ L + 1) : ∀ x < L, Conn a b L 0 x := by
  induction h : a + b using Nat.strong_induction_on generalizing a b L with
  | _ n ih =>
    have key : ∀ a b L, a ≤ b → a + b = n → 0 < a → 0 < b → Nat.Coprime a b →
        a + b ≤ L + 1 → ∀ x < L, Conn a b L 0 x := by
      intro a b L hab hn ha hb hcop hL
      rcases Nat.lt_or_ge a 2 with ha1 | ha2
      · obtain rfl : a = 1 := by omega
        exact conn_one b L
      have hlt : a < b := by
        rcases hab.lt_or_eq with h | rfl
        · exact h
        · rw [Nat.coprime_self] at hcop; omega
      have hcop' : Nat.Coprime a (b - a) := (Nat.coprime_sub_self_right hab).2 hcop
      have hsub :=
        ih b (by omega) a (b - a) (L - a) (by omega) (by omega) hcop' (by omega) (by omega)
      intro x hx
      by_cases hxa : x < L - a
      · exact conn_lift hab (hsub x hxa)
      · exact Relation.EqvGen.trans _ (x - a) _ (conn_lift hab (hsub (x - a) (by omega)))
          (Relation.EqvGen.rel _ _ ⟨Or.inl (by omega), hx⟩)
    rcases le_total a b with hab | hba
    · exact key a b L hab h ha hb hcop hL
    · intro x hx
      exact conn_comm (key b a L hba (by omega) hb ha hcop.symm (by omega) x hx)

/-- Fifths and octaves span a keyboard of 18 keys. -/
theorem keyboard_18 : ∀ x < 18, Conn 7 12 18 0 x :=
  connected 7 12 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fifths and octaves span the 88 keys of a piano. -/
theorem keyboard_88 : ∀ x < 88, Conn 7 12 88 0 x :=
  connected 7 12 88 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The two components of the 17-key keyboard. -/
def side17 (x : ℕ) : Bool := x ∈ [1, 3, 6, 8, 10, 13, 15]

/-- **17 keys are not enough**: fifths and octaves split a 17-key keyboard in two. -/
theorem not_connected_17 : ¬ Conn 7 12 17 0 1 := by
  have inv : ∀ x y, Conn 7 12 17 x y → side17 x = side17 y := by
    intro x y h
    induction h with
    | rel x y hs =>
      obtain ⟨rfl | rfl, hlt⟩ := hs
      · have : x < 10 := by omega
        interval_cases x <;> decide
      · have : x < 5 := by omega
        interval_cases x <;> decide
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  intro h
  exact absurd (inv 0 1 h) (by decide)

/-! ## Chains that share a factor never connect -/

/-- **Steps never change the residue mod `gcd a b`.** Keys joined by `a`-steps and
`b`-steps lie in the same residue class modulo `gcd a b`, on a keyboard of any size. -/
theorem conn_mod {a b L x y : ℕ} (h : Conn a b L x y) :
    x % Nat.gcd a b = y % Nat.gcd a b := by
  induction h with
  | rel x y hs =>
    obtain ⟨rfl | rfl, -⟩ := hs
    · exact ((Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_left a b)).add_left x).symm
    · exact ((Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_right a b)).add_left x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Chains that share a factor never connect**: if `gcd a b ≠ 1`, neighbouring keys are
never joined, however long the keyboard. -/
theorem not_connected {a b L : ℕ} (hg : Nat.gcd a b ≠ 1) : ¬ Conn a b L 0 1 := by
  intro h
  have := conn_mod h
  rw [Nat.zero_mod, Nat.one_mod_eq_one.2 hg] at this
  omega

/-- **Spanning the keyboard exactly when coprime.** On a keyboard of at least `a + b - 1`
(and at least 2) keys, `a`-chains connected by `b`-steps reach every key if and only if `a`
and `b` are coprime. -/
theorem connected_iff (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) (hL : a + b ≤ L + 1)
    (hL2 : 2 ≤ L) : (∀ x < L, Conn a b L 0 x) ↔ Nat.Coprime a b :=
  ⟨fun h => by_contra fun hc => not_connected hc (h 1 (by omega)),
    fun hc => connected a b L ha hb hc hL⟩

/-- **Major thirds and octaves split the keyboard in four.** A major third is 4 keys and an
octave 12; since 4 divides 12, keys connected by thirds and octaves agree mod 4, so the
keyboard falls into four separate systems (the four augmented triads). -/
theorem thirds_mod {L x y : ℕ} (h : Conn 4 12 L x y) : x % 4 = y % 4 := by
  simpa using conn_mod h

/-- On a piano, thirds and octaves never connect neighbouring keys. -/
theorem thirds_not_connected_88 : ¬ Conn 4 12 88 0 1 :=
  not_connected (by norm_num)

/-! ## Tuning with pure chain intervals -/

section Tuning

variable {a b L : ℕ} {t : ℕ → ℝ} {φ : ℝ}

/-- Every `a`-step on the keyboard is the pure chain interval `φ`. -/
def PureChains (a L : ℕ) (t : ℕ → ℝ) (φ : ℝ) : Prop := ∀ x, x + a < L → t (x + a) = t x + φ

lemma chain_formula (ht : PureChains a L t φ) :
    ∀ q r, r + a * q < L → t (r + a * q) = t r + q * φ := by
  intro q
  induction q with
  | zero => intro r _; simp
  | succ q ih =>
    intro r hr
    have e : r + a * (q + 1) = r + a * q + a := by ring
    rw [e] at hr ⊢
    rw [ht _ hr, ih r (lt_of_le_of_lt (Nat.le_add_right _ _) hr)]
    push_cast; ring

/-- Each key is its chain's lowest key plus whole chain intervals. -/
lemma t_mod (ht : PureChains a L t φ) {x : ℕ} (hx : x < L) :
    t x = t (x % a) + (x / a : ℕ) * φ := by
  have h := chain_formula ht (x / a) (x % a) (by rw [Nat.mod_add_div]; exact hx)
  rwa [Nat.mod_add_div] at h

/-- **One connector size per chain.** With pure chain intervals, the `b`-step from any key
has the size of the `b`-step from the lowest key of its chain. -/
theorem octave_const (ht : PureChains a L t φ) {x : ℕ} (hx : x + b < L) :
    t (x + b) - t x = t (x % a + b) - t (x % a) := by
  have h1 := t_mod ht hx
  have h2 := t_mod ht (x := x) (by omega)
  have h3 := t_mod ht (x := x % a + b) (by have := Nat.mod_le x a; omega)
  have h4 := t_mod ht (x := x % a) (by have := Nat.mod_le x a; omega)
  have e1 : (x + b) % a = (x % a + b) % a := (Nat.mod_add_mod x a b).symm
  have e2 : (x + b) / a = (x % a + b) / a + x / a := by
    conv_lhs => rw [← Nat.mod_add_div x a]
    rw [show x % a + a * (x / a) + b = x % a + b + a * (x / a) by ring]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [Nat.add_mul_div_left _ _ ha]
  have e3 : (x % a) % a = x % a := Nat.mod_mod x a
  have e4 : x % a / a = 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact Nat.div_eq_of_lt (Nat.mod_lt x ha)
  rw [h1, h2, h3, h4, e1, e2, e3, e4]
  push_cast
  ring

/-- **A connector that is a multiple of the chain interval is forced.** If `a` divides `b`,
the `b`-step stays on its own chain, so with pure chain intervals it is exactly `b / a`
chain intervals: there is no freedom left to absorb a comma. -/
theorem connector_forced (ht : PureChains a L t φ) (ha : 0 < a) (hab : a ∣ b) {x : ℕ}
    (hx : x + b < L) : t (x + b) - t x = (b / a : ℕ) * φ := by
  obtain ⟨k, rfl⟩ := hab
  rw [chain_formula ht k x hx, Nat.mul_div_cancel_left k ha]
  ring

/-- Rotating the residues by one leaves a sum over them unchanged. -/
lemma sum_rot1 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ r ∈ range (n + 1), f ((r + 1) % (n + 1)) = ∑ r ∈ range (n + 1), f r := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Rotating the residues by `b` leaves a sum over them unchanged. -/
lemma sum_rot {M : Type*} [AddCommMonoid M] (f : ℕ → M) (ha : 0 < a) (b : ℕ) :
    ∑ r ∈ range a, f ((r + b) % a) = ∑ r ∈ range a, f r := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  induction b with
  | zero =>
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    rw [add_zero, Nat.mod_eq_of_lt hr]
  | succ b ih =>
    rw [← ih, ← sum_rot1 (fun r => f ((r + b) % (n + 1))) n]
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.mod_add_mod, add_right_comm, add_assoc]

/-- `∑_{r < a} ⌊(r + b) / a⌋ = b`. -/
lemma sum_div (ha : 0 < a) (b : ℕ) : ∑ r ∈ range a, (r + b) / a = b := by
  have h1 : ∑ r ∈ range a, (r + b) = a * ∑ r ∈ range a, (r + b) / a +
      ∑ r ∈ range a, (r + b) % a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (Nat.div_add_mod _ _).symm
  have h2 : ∑ r ∈ range a, (r + b) % a = ∑ r ∈ range a, r := sum_rot id ha b
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have : a * ∑ r ∈ range a, (r + b) / a = a * b := by omega
  exact Nat.eq_of_mul_eq_mul_left ha this

/-- **The connectors add up to `b` chain intervals.** With pure chain intervals on a
keyboard of at least `a + b` keys, the sizes of the `b`-steps from the `a` chains add up to
exactly `b φ`. -/
theorem octave_sum (ht : PureChains a L t φ) (ha : 0 < a) (hL : a + b ≤ L) :
    ∑ r ∈ range a, (t (r + b) - t r) = b * φ := by
  have h : ∀ r ∈ range a, t (r + b) = t ((r + b) % a) + ((r + b) / a : ℕ) * φ := by
    intro r hr
    rw [Finset.mem_range] at hr
    exact t_mod ht (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    sum_rot t ha b, ← Finset.sum_mul]
  have := sum_div ha b
  have hc : (∑ r ∈ range a, (((r + b) / a : ℕ) : ℝ)) = b := by exact_mod_cast this
  rw [hc]
  ring

/-- **Any connector sizes adding up to `b φ` are realised.** For coprime `a` and `b`, given
connector sizes `O 0, …, O (a - 1)` with `∑ O r = b φ` and a starting pitch `t₀`, there is a
tuning of all keys with pure chain intervals in which the `b`-step from every key of chain
`r` has size `O r`. -/
theorem exists_tuning (ha : 0 < a) (hcop : Nat.Coprime a b) (O : ℕ → ℝ)
    (hO : ∑ r ∈ range a, O r = b * φ) (t₀ : ℝ) :
    ∃ t : ℕ → ℝ, t 0 = t₀ ∧ (∀ x, t (x + a) = t x + φ) ∧
      ∀ x, t (x + b) - t x = O (x % a) := by
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · -- a single chain
    obtain rfl : a = 1 := by omega
    refine ⟨fun x => t₀ + x * φ, by simp, fun x => by push_cast; ring, fun x => ?_⟩
    simp only [Finset.range_one, Finset.sum_singleton] at hO
    rw [Nat.mod_one, hO]
    push_cast; ring
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm (by omega : 1 < a)
  -- the defect of each connector against whole chain intervals; the defects sum to zero
  set c : ℕ → ℝ := fun r => O r - ((r + b) / a : ℕ) * φ with hc
  have hcsum : ∑ r ∈ range a, c r = 0 := by
    simp only [hc, Finset.sum_sub_distrib, ← Finset.sum_mul, hO]
    have := sum_div (by omega : 0 < a) b
    have h' : (∑ r ∈ range a, (((r + b) / a : ℕ) : ℝ)) = b := by exact_mod_cast this
    rw [h']; ring
  -- `j r` is the position of residue `r` along the cycle `0, b, 2b, … (mod a)`
  have hjb : ∀ r, (r * v % a) * b % a = r % a := by
    intro r
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, mul_comm v b, hv,
      mul_one, Nat.mod_mod]
  have hbj : ∀ i, (i * b % a) * v % a = i % a := by
    intro i
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, hv, mul_one,
      Nat.mod_mod]
  -- the cycle visits every residue once, so the defects along it also sum to zero
  have hcyc : ∑ i ∈ range a, c (i * b % a) = 0 := by
    rw [← hcsum]
    apply Finset.sum_nbij' (fun i => i * b % a) (fun r => r * v % a)
    · intro i _; rw [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
    · intro r _; rw [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
    · intro i hi; rw [Finset.mem_range] at hi; rw [hbj, Nat.mod_eq_of_lt hi]
    · intro r hr; rw [Finset.mem_range] at hr; rw [hjb, Nat.mod_eq_of_lt hr]
    · intro i _; rfl
  set T : ℕ → ℝ := fun r => t₀ + ∑ i ∈ range (r * v % a), c (i * b % a) with hT
  refine ⟨fun x => T (x % a) + (x / a : ℕ) * φ, ?_, ?_, ?_⟩
  · simp [hT]
  · intro x
    simp only
    rw [Nat.add_mod_right, Nat.add_div_right _ (by omega)]
    push_cast; ring
  · intro x
    simp only
    set r := x % a with hr
    have hra : r < a := Nat.mod_lt _ (by omega)
    have e1 : (x + b) % a = (r + b) % a := (Nat.mod_add_mod x a b).symm
    have e2 : (x + b) / a = (r + b) / a + x / a := by
      conv_lhs => rw [← Nat.mod_add_div x a]
      rw [show x % a + a * (x / a) + b = x % a + b + a * (x / a) by ring,
        Nat.add_mul_div_left _ _ (by omega)]
    rw [e1, e2]
    -- the cycle position steps by one from `r` to `(r + b) % a`
    have hstep : (r + b) % a * v % a = (r * v % a + 1) % a := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, add_mul, Nat.add_mod, hv]
    have hjr : r * v % a < a := Nat.mod_lt _ (by omega)
    have hcr : c (r * v % a * b % a) = c r := by rw [hjb, Nat.mod_eq_of_lt hra]
    have hdiff : T ((r + b) % a) - T r = c r := by
      simp only [hT]
      rw [hstep]
      rcases Nat.lt_or_ge (r * v % a + 1) a with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Finset.sum_range_succ, hcr]
        ring
      · have heq : r * v % a + 1 = a := by omega
        rw [heq, Nat.mod_self, Finset.sum_range_zero]
        have := hcyc
        have e : range a = range (r * v % a + 1) := by rw [heq]
        rw [e, Finset.sum_range_succ, hcr] at this
        linarith
    have hO' : O r = c r + ((r + b) / a : ℕ) * φ := by simp only [hc]; ring
    rw [hO']
    push_cast
    linarith [hdiff]

end Tuning

/-! ## Fifths and octaves -/

/-- **With pure fifths, the 7 octaves span 12 pure fifths.** On a keyboard of at least 19
keys tuned with pure fifths, the 7 octave sizes (one per chain of fifths) add up to exactly
12 pure fifths: the Pythagorean comma is spread across the 7 octaves. -/
theorem octaves_sum_fifth {L : ℕ} {t : ℕ → ℝ} (hL : 19 ≤ L)
    (ht : PureChains 7 L t (logb 2 (3 / 2))) :
    ∑ r ∈ range 7, (t (r + 12) - t r) = 12 * logb 2 (3 / 2) := by
  have := octave_sum (b := 12) ht (by norm_num) (by omega)
  push_cast at this
  exact this

/-- **Any 7 octave sizes spanning 12 pure fifths are realised** by a tuning with pure fifths
across the whole keyboard. -/
theorem exists_tuning_fifth (O : ℕ → ℝ) (hO : ∑ r ∈ range 7, O r = 12 * logb 2 (3 / 2))
    (t₀ : ℝ) :
    ∃ t : ℕ → ℝ, t 0 = t₀ ∧ (∀ x, t (x + 7) = t x + logb 2 (3 / 2)) ∧
      ∀ x, t (x + 12) - t x = O (x % 7) :=
  exists_tuning (a := 7) (b := 12) (by norm_num) (by norm_num) O (by push_cast; exact hO) t₀

/-- **Equal octaves are Equal Pythagorean.** If the 7 octaves of a pure-fifth tuning are all
the same size `o` (in octaves), then the octave ratio `2^o` is exactly `2 s*`, the Equal
Pythagorean stretched octave. -/
theorem equal_octaves_eq_stretch {o : ℝ} (ho : 7 * o = 12 * logb 2 (3 / 2)) :
    (2 : ℝ) ^ o = 2 * stretch := by
  have h7 : ((2 : ℝ) ^ o) ^ 7 = (2 * stretch) ^ 7 := by
    rw [two_stretch_pow_seven, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show o * ((7 : ℕ) : ℝ) = logb 2 (3 / 2) * ((12 : ℕ) : ℝ) by push_cast; linarith,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
    norm_num
  exact (pow_left_inj₀ (by positivity) two_stretch_pos.le (by norm_num)).1 h7

/-! ## Pure major thirds in twelve keys -/

/-- **Pure major thirds cannot give pure octaves in twelve keys.** If every 4-key step is a
pure major third 5/4, every 12-key octave is three pure thirds, 125/64, which falls short of
a pure octave by the lesser diesis 128/125. -/
theorem pure_thirds_octave {L x : ℕ} {t : ℕ → ℝ} (ht : PureChains 4 L t (logb 2 (5 / 4)))
    (hx : x + 12 < L) :
    t (x + 12) - t x + logb 2 (128 / 125) = 1 ∧ 0 < logb 2 (128 / 125) := by
  refine ⟨?_, Real.logb_pos (by norm_num) (by norm_num)⟩
  rw [connector_forced ht (by norm_num) (by norm_num) hx]
  have h3 : ((12 / 4 : ℕ) : ℝ) * logb 2 (5 / 4) = logb 2 ((5 / 4) ^ 3) := by
    rw [Real.logb_pow]
  rw [h3, ← Real.logb_mul (by norm_num) (by norm_num)]
  norm_num

end Chains

end TuningLean
