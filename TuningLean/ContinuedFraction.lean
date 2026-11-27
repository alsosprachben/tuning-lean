import Mathlib
import TuningLean.Records

/-!
# Comma space is the convergents and semiconvergents of the continued fraction

For an irrational `0 < α < 1`, the continued fraction of `α` is computed by the Gauss map:
the complete quotients are `ζ₀ = α`, `ζₖ₊₁ = 1 / fract ζₖ`, the partial quotients are
`aₖ = ⌊ζₖ⌋`, and the convergents `Pₖ₊₁ / Qₖ₊₁` satisfy
`Qₖ₊₂ = aₖ₊₁ Qₖ₊₁ + Qₖ` (with `Q₀ = 0`, `Q₁ = 1`) and likewise for `P` (`P₀ = 1`, `P₁ = 0`).
The fractions `(Pₖ + i Pₖ₊₁) / (Qₖ + i Qₖ₊₁)` with `1 ≤ i ≤ aₖ₊₁` are the
semiconvergents; `i = aₖ₊₁` gives the next convergent `Pₖ₊₂ / Qₖ₊₂`.

* `commaSpace_iff_semiconvergent`: a circle of `N ≥ 2` notes spanning `D` octaves is in
  comma space if and only if `D / N` is a convergent or semiconvergent of `α`.
* `CommaSpace.cfState`: more precisely, every state of comma space is a bracket formed by
  a convergent and a semiconvergent of the preceding run.
-/

open Real

namespace TuningLean

namespace CF

/-- The complete quotients of the continued fraction: `ζ₀ = α`, `ζₖ₊₁ = 1 / fract ζₖ`. -/
noncomputable def ζ (α : ℝ) : ℕ → ℝ
  | 0 => α
  | k + 1 => (Int.fract (ζ α k))⁻¹

/-- The partial quotients `aₖ = ⌊ζₖ⌋`. -/
noncomputable def a (α : ℝ) (k : ℕ) : ℕ := ⌊ζ α k⌋₊

/-- Convergent denominators, shifted by one: `Q (k + 1)` is the `k`th denominator. -/
noncomputable def Q (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => a α (k + 1) * Q α (k + 1) + Q α k

/-- Convergent numerators, shifted by one: `P (k + 1)` is the `k`th numerator. -/
noncomputable def P (α : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => a α (k + 1) * P α (k + 1) + P α k

/-- The error `Q α - P` of a convergent, in octaves. -/
noncomputable def E (α : ℝ) (k : ℕ) : ℝ := (Q α k : ℝ) * α - P α k

lemma Q_rec (α : ℝ) (k : ℕ) : Q α (k + 2) = a α (k + 1) * Q α (k + 1) + Q α k := rfl
lemma P_rec (α : ℝ) (k : ℕ) : P α (k + 2) = a α (k + 1) * P α (k + 1) + P α k := rfl
lemma Q_zero (α : ℝ) : Q α 0 = 0 := rfl
lemma Q_one (α : ℝ) : Q α 1 = 1 := rfl
lemma P_zero (α : ℝ) : P α 0 = 1 := rfl
lemma P_one (α : ℝ) : P α 1 = 0 := rfl

/-- The determinant of consecutive convergents is `±1`. -/
lemma det (α : ℝ) (k : ℕ) :
    (Q α (k + 1) : ℤ) * P α k - Q α k * P α (k + 1) = (-1) ^ k := by
  induction k with
  | zero => simp [Q_one, Q_zero, P_one, P_zero]
  | succ k ih =>
    rw [Q_rec, P_rec, pow_succ]
    push_cast
    linear_combination (-1 : ℤ) * ih

section

variable {α : ℝ} (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
include hirr

lemma zeta_irr (k : ℕ) : Irrational (ζ α k) := by
  induction k with
  | zero => exact hirr
  | succ k ih =>
    change Irrational (Int.fract (ζ α k))⁻¹
    rw [← Int.self_sub_floor]
    exact (Irrational.sub_intCast ih _).inv

lemma fract_zeta_pos (k : ℕ) : 0 < Int.fract (ζ α k) := by
  rcases (Int.fract_nonneg (ζ α k)).lt_or_eq with h | h
  · exact h
  · exfalso
    have := Int.self_sub_floor (ζ α k)
    rw [← h] at this
    exact (zeta_irr hirr k).ne_int ⌊ζ α k⌋ (by linarith)

lemma zeta_succ_gt_one (k : ℕ) : 1 < ζ α (k + 1) :=
  (one_lt_inv₀ (fract_zeta_pos hirr k)).2 (Int.fract_lt_one _)

include h0 in
lemma zeta_pos (k : ℕ) : 0 < ζ α k := by
  cases k with
  | zero => exact h0
  | succ k => linarith [zeta_succ_gt_one hirr k]

include h0 in
lemma fract_zeta_eq (k : ℕ) : Int.fract (ζ α k) = ζ α k - a α k := by
  have hz := (zeta_pos hirr h0 k).le
  unfold a
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [Nat.floor_le hz], by linarith [Nat.lt_floor_add_one (ζ α k)],
    (⌊ζ α k⌋₊ : ℤ), by push_cast; ring⟩

include h0 in
lemma a_lt_zeta (k : ℕ) : (a α k : ℝ) < ζ α k := by
  have := fract_zeta_pos hirr k
  rw [fract_zeta_eq hirr h0] at this
  linarith

lemma a_pos (k : ℕ) : 1 ≤ a α (k + 1) :=
  Nat.le_floor (by push_cast; exact (zeta_succ_gt_one hirr k).le)

include h0 in
lemma zeta_succ_eq (k : ℕ) : ζ α (k + 1) = (ζ α k - a α k)⁻¹ := by
  rw [← fract_zeta_eq hirr h0]; rfl

lemma Q_pos (k : ℕ) : 1 ≤ Q α (k + 1) := by
  induction k with
  | zero => simp [Q_one]
  | succ k ih =>
    rw [Q_rec]
    have := a_pos hirr k
    nlinarith

omit hirr in
lemma E_rec (k : ℕ) : E α (k + 2) = a α (k + 1) * E α (k + 1) + E α k := by
  unfold E; rw [Q_rec, P_rec]; push_cast; ring

include h0 h1 in
/-- **The key identity** `Eₖ = -ζₖ₊₁ Eₖ₊₁`: each convergent's error is the next one's,
scaled by the complete quotient and with the opposite sign. -/
lemma E_key (k : ℕ) : E α k = -ζ α (k + 1) * E α (k + 1) := by
  induction k with
  | zero =>
    have hf : Int.fract α = α := Int.fract_eq_self.2 ⟨h0.le, h1⟩
    change E α 0 = -(Int.fract (ζ α 0))⁻¹ * E α 1
    unfold E
    simp only [Q_zero, P_zero, Q_one, P_one, ζ, hf]
    field_simp
    ring
  | succ k ih =>
    have hf := fract_zeta_pos hirr (k + 1)
    rw [fract_zeta_eq hirr h0] at hf
    rw [zeta_succ_eq hirr h0 (k + 1), E_rec, ih]
    field_simp
    ring

lemma E_ne (k : ℕ) : E α (k + 1) ≠ 0 := by
  unfold E
  intro e
  apply ThreeGap.mul_ne_int hirr (j := (Q α (k + 1) : ℤ)) (by have := Q_pos hirr k; omega)
    (P α (k + 1) : ℤ)
  push_cast
  linarith

include h0 h1 in
/-- Consecutive convergents lie on opposite sides of `α`. -/
lemma E_alt (k : ℕ) : E α (k + 1) * E α (k + 2) < 0 := by
  rw [E_key hirr h0 h1 (k + 1)]
  have hz := zeta_pos hirr h0 (k + 2)
  have hE := E_ne hirr (k + 1)
  have : 0 < E α (k + 2) ^ 2 := by positivity
  nlinarith

include h0 h1 in
/-- The error of the semiconvergent `(Pₖ + i Pₖ₊₁) / (Qₖ + i Qₖ₊₁)`. -/
lemma semi_err (k i : ℕ) :
    ((Q α k + i * Q α (k + 1) : ℕ) : ℝ) * α - ((P α k + i * P α (k + 1) : ℕ) : ℝ) =
      ((i : ℝ) - ζ α (k + 1)) * E α (k + 1) := by
  have := E_key hirr h0 h1 k
  unfold E at this ⊢
  push_cast
  linear_combination this

include h0 in
lemma semi_coef_neg {k i : ℕ} (hi : i ≤ a α (k + 1)) : (i : ℝ) - ζ α (k + 1) < 0 := by
  have := a_lt_zeta hirr h0 (k + 1)
  have : (i : ℝ) ≤ a α (k + 1) := by exact_mod_cast hi
  linarith

end

/-- A state of comma space described by the continued fraction: the bracket formed by the
convergent `Pₖ₊₁ / Qₖ₊₁` and the semiconvergent `(Pₖ + j Pₖ₊₁) / (Qₖ + j Qₖ₊₁)`, with
`j < aₖ₊₁`, assigned to the above-1 record `(m, d)` or the below-1 record `(m', d')` by
the side of the convergent. -/
def CFState (α : ℝ) (k j m d m' d' : ℕ) : Prop :=
  j < a α (k + 1) ∧ 0 < Q α k + j * Q α (k + 1) ∧
    ((0 < E α (k + 1) ∧ m = Q α (k + 1) ∧ d = P α (k + 1) ∧
        m' = Q α k + j * Q α (k + 1) ∧ d' = P α k + j * P α (k + 1)) ∨
      (E α (k + 1) < 0 ∧ m' = Q α (k + 1) ∧ d' = P α (k + 1) ∧
        m = Q α k + j * Q α (k + 1) ∧ d = P α k + j * P α (k + 1)))

end CF

open CF

variable {α : ℝ}

/-- **Every state of comma space is a continued-fraction bracket.** -/
theorem CommaSpace.cfState (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {N D m d m' d' : ℕ} (hc : CommaSpace α N D m d m' d') :
    ∃ k j, CFState α k j m d m' d' := by
  induction hc with
  | base =>
    by_cases ha : 2 ≤ a α 1
    · refine ⟨0, 1, by change 1 < a α 1; omega, by simp [Q_zero, Q_one],
        Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · change 0 < (Q α 1 : ℝ) * α - P α 1
        rw [Q_one, P_one]; push_cast; linarith
      all_goals simp [Q_zero, Q_one, P_zero, P_one]
    · have ha1 : a α 1 = 1 := by have : 1 ≤ a α 1 := a_pos hirr 0; omega
      have hE1 : 0 < E α 1 := by
        change 0 < (Q α 1 : ℝ) * α - P α 1
        rw [Q_one, P_one]; push_cast; linarith
      have hE2 : E α 2 < 0 := by have := E_alt hirr h0 h1 0; nlinarith
      refine ⟨1, 0, by have : 1 ≤ a α (1 + 1) := a_pos hirr 1; omega, by simp [Q_one],
        Or.inr ⟨hE2, ?_, ?_, ?_, ?_⟩⟩
      · change 1 = a α 1 * Q α 1 + Q α 0; simp [ha1, Q_zero, Q_one]
      · change 1 = a α 1 * P α 1 + P α 0; simp [P_zero, P_one]
      all_goals simp [Q_one, P_one]
  | @stepAbove N D m d m' d' hc' ha ih =>
    obtain ⟨k, j, hj, hpos, hcase⟩ := ih
    have ht := hc'.twoStep h0 h1
    have hN := ht.hN
    have hD := ht.hD
    rcases hcase with ⟨hE, rfl, rfl, rfl, rfl⟩ | ⟨hE, rfl, rfl, rfl, rfl⟩
    · -- the mediant lies on the semiconvergent's side, below 1/1: impossible here
      exfalso
      have hNe : N = Q α k + (j + 1) * Q α (k + 1) := by rw [hN]; ring
      have hDe : D = P α k + (j + 1) * P α (k + 1) := by rw [hD]; ring
      rw [hNe, hDe] at ha
      have hs := semi_err hirr h0 h1 k (j + 1)
      have hneg := semi_coef_neg hirr h0 (k := k) (i := j + 1) (by omega)
      have := mul_neg_of_neg_of_pos hneg hE
      linarith
    · have hNe : N = Q α k + (j + 1) * Q α (k + 1) := by rw [hN]; ring
      have hDe : D = P α k + (j + 1) * P α (k + 1) := by rw [hD]; ring
      by_cases hj1 : j + 1 < a α (k + 1)
      · exact ⟨k, j + 1, hj1, by have := Q_pos hirr k; nlinarith,
          Or.inr ⟨hE, rfl, rfl, hNe, hDe⟩⟩
      · have hja : a α (k + 1) = j + 1 := by omega
        have hE2 : 0 < E α (k + 2) := by have := E_alt hirr h0 h1 k; nlinarith
        refine ⟨k + 1, 0, by have := a_pos hirr (k + 1); omega,
          by have := Q_pos hirr k; simp; omega, Or.inl ⟨hE2, ?_, ?_, ?_, ?_⟩⟩
        · rw [Q_rec, hja, hNe]; ring
        · rw [P_rec, hja, hDe]; ring
        · simp
        · simp
  | @stepBelow N D m d m' d' hc' hb ih =>
    obtain ⟨k, j, hj, hpos, hcase⟩ := ih
    have ht := hc'.twoStep h0 h1
    have hN := ht.hN
    have hD := ht.hD
    rcases hcase with ⟨hE, rfl, rfl, rfl, rfl⟩ | ⟨hE, rfl, rfl, rfl, rfl⟩
    · have hNe : N = Q α k + (j + 1) * Q α (k + 1) := by rw [hN]; ring
      have hDe : D = P α k + (j + 1) * P α (k + 1) := by rw [hD]; ring
      by_cases hj1 : j + 1 < a α (k + 1)
      · exact ⟨k, j + 1, hj1, by have := Q_pos hirr k; nlinarith,
          Or.inl ⟨hE, rfl, rfl, hNe, hDe⟩⟩
      · have hja : a α (k + 1) = j + 1 := by omega
        have hE2 : E α (k + 2) < 0 := by have := E_alt hirr h0 h1 k; nlinarith
        refine ⟨k + 1, 0, by have := a_pos hirr (k + 1); omega,
          by have := Q_pos hirr k; simp; omega, Or.inr ⟨hE2, ?_, ?_, ?_, ?_⟩⟩
        · rw [Q_rec, hja, hNe]; ring
        · rw [P_rec, hja, hDe]; ring
        · simp
        · simp
    · -- the mediant lies on the semiconvergent's side, above 1/1: impossible here
      exfalso
      have hNe : N = Q α k + (j + 1) * Q α (k + 1) := by rw [hN]; ring
      have hDe : D = P α k + (j + 1) * P α (k + 1) := by rw [hD]; ring
      rw [hNe, hDe] at hb
      have hs := semi_err hirr h0 h1 k (j + 1)
      have hneg := semi_coef_neg hirr h0 (k := k) (i := j + 1) (by omega)
      have := mul_pos_of_neg_of_neg hneg hE
      linarith

/-- A bracket `d/m < α < d'/m'` with determinant `±1` is a `TwoStep` state. -/
lemma twoStep_of_bracket {m d m' d' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (ha : (d : ℝ) < m * α) (hb : (m' : ℝ) * α < d')
    (hdet : (m : ℤ) * d' - d * m' = 1 ∨ (m : ℤ) * d' - d * m' = -1) :
    TwoStep α (m + m') (d + d') m d m' d' := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hpos : (d : ℝ) * m' < m * d' := by
    have e1 := mul_lt_mul_of_pos_right ha hmr'
    have e2 := mul_lt_mul_of_pos_left hb hmr
    nlinarith
  have hposz : (d : ℤ) * m' < m * d' := by exact_mod_cast hpos
  have h1 : (m : ℤ) * d' - d * m' = 1 := by omega
  refine ⟨rfl, rfl, hm, hm', ?_, ha, hb⟩
  zify
  linear_combination h1

/-- **Every convergent and semiconvergent is in comma space.** -/
theorem semiconvergent_commaSpace (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {k i : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a α (k + 1)) (hN : 2 ≤ Q α k + i * Q α (k + 1)) :
    ∃ m d m' d', CommaSpace α (Q α k + i * Q α (k + 1)) (P α k + i * P α (k + 1))
      m d m' d' := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hQ := Q_pos hirr k
  have hsemi : 0 < Q α k + j * Q α (k + 1) := by
    cases k with
    | zero => simp [Q_zero, Q_one] at hN ⊢; omega
    | succ k => have := Q_pos hirr k; omega
  have hs := semi_err hirr h0 h1 k j
  have hneg := semi_coef_neg hirr h0 (k := k) (i := j) (by omega)
  have hdet := CF.det α k
  have hdet' : ((Q α (k + 1) : ℤ) * (P α k + j * P α (k + 1)) -
      P α (k + 1) * (Q α k + j * Q α (k + 1))) = (-1) ^ k := by
    rw [← hdet]; ring
  have hpm : ((-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1) := neg_one_pow_eq_or ℤ k
  have hNe : Q α k + (j + 1) * Q α (k + 1) =
      Q α (k + 1) + (Q α k + j * Q α (k + 1)) := by ring
  have hDe : P α k + (j + 1) * P α (k + 1) =
      P α (k + 1) + (P α k + j * P α (k + 1)) := by ring
  have hNe' : Q α k + (j + 1) * Q α (k + 1) =
      (Q α k + j * Q α (k + 1)) + Q α (k + 1) := by ring
  have hDe' : P α k + (j + 1) * P α (k + 1) =
      (P α k + j * P α (k + 1)) + P α (k + 1) := by ring
  rcases lt_or_gt_of_ne (E_ne hirr k) with hE | hE
  · -- the convergent is below 1/1, the semiconvergent above
    have hsp := mul_pos_of_neg_of_neg hneg hE
    have hdet2 : ((Q α k + j * Q α (k + 1) : ℕ) : ℤ) * (P α (k + 1) : ℕ) -
          ((P α k + j * P α (k + 1) : ℕ) : ℤ) * (Q α (k + 1) : ℕ) = 1 ∨
        ((Q α k + j * Q α (k + 1) : ℕ) : ℤ) * (P α (k + 1) : ℕ) -
          ((P α k + j * P α (k + 1) : ℕ) : ℤ) * (Q α (k + 1) : ℕ) = -1 := by
      push_cast
      rcases hpm with h | h
      · right; linear_combination -hdet' - h
      · left; linear_combination -hdet' - h
    have ht := twoStep_of_bracket (α := α) (m := Q α k + j * Q α (k + 1))
      (d := P α k + j * P α (k + 1)) (m' := Q α (k + 1)) (d' := P α (k + 1)) hsemi hQ
      (by linarith [hs, hsp]) (by unfold E at hE; linarith) hdet2
    rw [hNe', hDe']
    exact ⟨_, _, _, _, ThreeGap.TwoStep.toCommaSpace h0 h1 _ _ _ _ _ _ ht⟩
  · -- the convergent is above 1/1, the semiconvergent below
    have hsn := mul_neg_of_neg_of_pos hneg hE
    have hdet2 : ((Q α (k + 1) : ℕ) : ℤ) * ((P α k + j * P α (k + 1) : ℕ) : ℤ) -
          ((P α (k + 1) : ℕ) : ℤ) * ((Q α k + j * Q α (k + 1) : ℕ) : ℤ) = 1 ∨
        ((Q α (k + 1) : ℕ) : ℤ) * ((P α k + j * P α (k + 1) : ℕ) : ℤ) -
          ((P α (k + 1) : ℕ) : ℤ) * ((Q α k + j * Q α (k + 1) : ℕ) : ℤ) = -1 := by
      push_cast
      rcases hpm with h | h
      · left; linear_combination hdet' + h
      · right; linear_combination hdet' + h
    have ht := twoStep_of_bracket (α := α) (m := Q α (k + 1)) (d := P α (k + 1))
      (m' := Q α k + j * Q α (k + 1)) (d' := P α k + j * P α (k + 1)) hQ hsemi
      (by unfold E at hE; linarith) (by linarith [hs, hsn]) hdet2
    rw [hNe, hDe]
    exact ⟨_, _, _, _, ThreeGap.TwoStep.toCommaSpace h0 h1 _ _ _ _ _ _ ht⟩

/-- **Comma space is exactly the convergents and semiconvergents.** A circle of `N ≥ 2`
notes spanning `D` octaves is in comma space if and only if
`D / N = (Pₖ + i Pₖ₊₁) / (Qₖ + i Qₖ₊₁)` for some `k` and `1 ≤ i ≤ aₖ₊₁`: a semiconvergent
of `α`, or for `i = aₖ₊₁` the convergent `Pₖ₊₂ / Qₖ₊₂`. -/
theorem commaSpace_iff_semiconvergent (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {N D : ℕ} (hN : 2 ≤ N) :
    (∃ m d m' d', CommaSpace α N D m d m' d') ↔
      ∃ k i, 1 ≤ i ∧ i ≤ a α (k + 1) ∧
        N = Q α k + i * Q α (k + 1) ∧ D = P α k + i * P α (k + 1) := by
  constructor
  · rintro ⟨m, d, m', d', hc⟩
    have ht := hc.twoStep h0 h1
    obtain ⟨k, j, hj, -, hcase⟩ := hc.cfState hirr h0 h1
    refine ⟨k, j + 1, by omega, by omega, ?_, ?_⟩ <;>
      rcases hcase with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;>
      first | rw [ht.hN]; ring | rw [ht.hD]; ring
  · rintro ⟨k, i, hi1, hia, rfl, rfl⟩
    exact semiconvergent_commaSpace hirr h0 h1 hi1 hia hN


/-! ## Agreement with Mathlib's continued fractions

The `P`, `Q`, `a` above are those of Mathlib's `GenContFract.of α`, and `Pₖ₊₁ / Qₖ₊₁` is
Mathlib's `α.convergent k`. -/

namespace CF

variable {α : ℝ} (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
include hirr

lemma stream_eq (n : ℕ) :
    GenContFract.IntFractPair.stream α n = some (GenContFract.IntFractPair.of (ζ α n)) := by
  induction n with
  | zero => exact GenContFract.IntFractPair.stream_zero α
  | succ n ih =>
    exact GenContFract.IntFractPair.stream_succ_of_some ih (fract_zeta_pos hirr n).ne'

include h0 in
/-- Mathlib's partial denominators are the `aₖ₊₁`. -/
theorem of_s_get (n : ℕ) :
    (GenContFract.of α).s.get? n = some ⟨1, (a α (n + 1) : ℝ)⟩ := by
  rw [GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_eq hirr (n + 1))]
  have hz := (zeta_pos hirr h0 (n + 1)).le
  simp only [GenContFract.IntFractPair.of, a, ← Int.natCast_floor_eq_floor hz]
  push_cast
  rfl

include h0 h1 in
/-- Mathlib's continuants are the `Pₖ₊₁` and `Qₖ₊₁`. -/
theorem of_nums_dens (n : ℕ) :
    (GenContFract.of α).nums n = P α (n + 1) ∧ (GenContFract.of α).dens n = Q α (n + 1) ∧
      (GenContFract.of α).nums (n + 1) = P α (n + 2) ∧
      (GenContFract.of α).dens (n + 1) = Q α (n + 2) := by
  have hh : (GenContFract.of α).h = 0 := by
    rw [GenContFract.of_h_eq_floor, Int.floor_eq_zero_iff.2 ⟨h0.le, h1⟩]; simp
  induction n with
  | zero =>
    have hs := of_s_get hirr h0 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [GenContFract.zeroth_num_eq_h, hh, P_one]; simp
    · rw [GenContFract.zeroth_den_eq_one, Q_one]; simp
    · rw [GenContFract.first_num_eq hs, hh, P_rec, P_one, P_zero]; simp
    · rw [GenContFract.first_den_eq hs, Q_rec, Q_one, Q_zero]; simp
  | succ n ih =>
    obtain ⟨hn0, hd0, hn1, hd1⟩ := ih
    have hs := of_s_get hirr h0 (n + 1)
    refine ⟨hn1, hd1, ?_, ?_⟩
    · rw [GenContFract.nums_recurrence hs hn0 hn1, P_rec α (n + 1)]; push_cast; ring
    · rw [GenContFract.dens_recurrence hs hd0 hd1, Q_rec α (n + 1)]; push_cast; ring

include h0 h1 in
/-- **Mathlib's convergents**: `α.convergent k = Pₖ₊₁ / Qₖ₊₁`. -/
theorem convergent_eq (k : ℕ) : (α.convergent k : ℝ) = (P α (k + 1) : ℝ) / Q α (k + 1) := by
  rw [← Real.convs_eq_convergent]
  obtain ⟨hn, hd, -, -⟩ := of_nums_dens hirr h0 h1 k
  change (GenContFract.of α).nums k / (GenContFract.of α).dens k = _
  rw [hn, hd]

end CF

/-- **For the fifth**: the comma space of the fifth is exactly its convergents and
semiconvergents, `D / N = (Pₖ + i Pₖ₊₁) / (Qₖ + i Qₖ₊₁)` with `1 ≤ i ≤ aₖ₊₁`. -/
theorem commaSpace_fifth_iff_semiconvergent {N D : ℕ} (hN : 2 ≤ N) :
    (∃ m d m' d', CommaSpace (logb 2 (3 / 2)) N D m d m' d') ↔
      ∃ k i, 1 ≤ i ∧ i ≤ CF.a (logb 2 (3 / 2)) (k + 1) ∧
        N = CF.Q (logb 2 (3 / 2)) k + i * CF.Q (logb 2 (3 / 2)) (k + 1) ∧
        D = CF.P (logb 2 (3 / 2)) k + i * CF.P (logb 2 (3 / 2)) (k + 1) :=
  commaSpace_iff_semiconvergent log2_fifth_irrational log2_fifth_pos log2_fifth_lt_one hN

end TuningLean
