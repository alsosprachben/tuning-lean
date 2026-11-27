import Mathlib
import TuningLean.ThreeGap

/-!
# Comma space is the set of record circles, and of Farey brackets

For an irrational interval with `0 < α < 1`:

* `commaSpace_iff_isRecord`: a circle of `N ≥ 2` notes is in comma space if and only if
  its comma is a **record**: closer to 1/1, on its side, than the comma of every smaller
  circle. Searching for record returns toward 1/1 from above (as `orbit.py` does) finds
  the above-1 half of comma space; from below, the below-1 half.
* `commaSpace_iff_isFarey`: the states of comma space are exactly the **Farey brackets**
  `d/m < α < d'/m'` with `m d' - d m' = 1`, as defined in Mathlib
  (`Real.Hurwitz.IsFarey`), with the circle the mediant `N = m + m'`, `D = d + d'`.
-/

open Real

namespace TuningLean

open ThreeGap

variable {α : ℝ}

/-- `N` is a record circle: its pitch is nearer the tonic, from above or from below, than
that of every smaller circle. -/
def IsRecord (α : ℝ) (N : ℕ) : Prop :=
  (∀ k, 0 < k → k < N → Int.fract ((N : ℝ) * α) < Int.fract ((k : ℝ) * α)) ∨
    (∀ k, 0 < k → k < N → Int.fract ((k : ℝ) * α) < Int.fract ((N : ℝ) * α))

/-- Every circle of comma space is a record. -/
theorem CommaSpace.isRecord (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {N D m d m' d' : ℕ} (hc : CommaSpace α N D m d m' d') : IsRecord α N := by
  have ht := hc.twoStep h0 h1
  obtain ⟨hfm, hmin⟩ := ht.smallest
  obtain ⟨-, hmax, hfm'⟩ := ht.largest
  have hN : (N : ℝ) = m + m' := by exact_mod_cast ht.hN
  have hD : (D : ℝ) = d + d' := by exact_mod_cast ht.hD
  have hε : (N : ℝ) * α - D = (m * α - d) - (d' - m' * α) := by rw [hN, hD]; ring
  have hab := ht.above
  have hbe := ht.below
  have hne : (N : ℝ) * α ≠ D :=
    mul_ne_int hirr (j := (N : ℤ)) (by have := ht.N_pos; omega) D
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- comma below 1/1: the new highest note
    right
    have hf : Int.fract ((N : ℝ) * α) = (N : ℝ) * α - D + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [Int.fract_nonneg ((m' : ℝ) * α)],
        by linarith, (D : ℤ) - 1, by push_cast; ring⟩
    intro k hk0 hkN
    have := hmax k hkN
    linarith [Int.fract_nonneg ((m : ℝ) * α)]
  · -- comma above 1/1: the new lowest note
    left
    have hf : Int.fract ((N : ℝ) * α) = (N : ℝ) * α - D := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith [Int.fract_lt_one ((m : ℝ) * α)], (D : ℤ),
        by push_cast; ring⟩
    intro k hk0 hkN
    have := hmin k hk0 hkN
    linarith

/-- Every `N ≥ 2` lies between a circle of comma space and the next one. -/
lemma CommaSpace.exists_bracket (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1) {N : ℕ}
    (hN : 2 ≤ N) :
    ∃ M D m d m' d', CommaSpace α M D m d m' d' ∧ M ≤ N ∧
      (((D : ℝ) < M * α ∧ N < M + m') ∨ ((M : ℝ) * α < D ∧ N < m + M)) := by
  have side : ∀ {M D : ℕ}, 0 < M → (D : ℝ) < M * α ∨ (M : ℝ) * α < D := fun {M D} hM =>
    (lt_or_gt_of_ne (mul_ne_int hirr (j := (M : ℤ)) (by omega) D)).symm.imp id id
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨2, 1, 1, 0, 1, 1, CommaSpace.base, le_rfl, ?_⟩
    rcases side (M := 2) (D := 1) (by norm_num) with h | h
    · exact Or.inl ⟨h, by norm_num⟩
    · exact Or.inr ⟨h, by norm_num⟩
  | succ N hN ih =>
    obtain ⟨M, D, m, d, m', d', hc, hMN, hs⟩ := ih
    have ht := hc.twoStep h0 h1
    have hm := ht.hm
    have hm' := ht.hm'
    have hMpos := ht.N_pos
    rcases hs with ⟨ha, hlt⟩ | ⟨hb, hlt⟩
    · by_cases hcase : N + 1 < M + m'
      · exact ⟨M, D, m, d, m', d', hc, by omega, Or.inl ⟨ha, hcase⟩⟩
      · have hc' := hc.stepAbove ha
        refine ⟨M + m', D + d', M, D, m', d', hc', by omega, ?_⟩
        rcases side (M := M + m') (D := D + d') (by omega) with h | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr ⟨h, by omega⟩
    · by_cases hcase : N + 1 < m + M
      · exact ⟨M, D, m, d, m', d', hc, by omega, Or.inr ⟨hb, hcase⟩⟩
      · have hc' := hc.stepBelow hb
        refine ⟨m + M, d + D, m, d, M, D, hc', by omega, ?_⟩
        rcases side (M := m + M) (D := d + D) (by omega) with h | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr ⟨h, by omega⟩

/-- Every record circle `N ≥ 2` is in comma space. -/
theorem IsRecord.commaSpace (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1) {N : ℕ}
    (hN : 2 ≤ N) (hr : IsRecord α N) : ∃ D m d m' d', CommaSpace α N D m d m' d' := by
  obtain ⟨M, D, m, d, m', d', hc, hMN, hs⟩ := CommaSpace.exists_bracket hirr h0 h1 hN
  rcases hMN.lt_or_eq with hMN | rfl
  swap
  · exact ⟨D, m, d, m', d', hc⟩
  exfalso
  have ht := hc.twoStep h0 h1
  have hM := ht.hN
  have hm := ht.hm
  have hm' := ht.hm'
  rcases hs with ⟨ha, hlt⟩ | ⟨hb, hlt⟩
  · -- the next circle `M + m'` has records `M` (lowest) and `m'` (highest)
    have ht' := (hc.stepAbove ha).twoStep h0 h1
    have hmin := ht'.smallest.2
    have hmax := ht'.largest.2.1
    rcases hr with hr | hr
    · have e1 := hr M (by omega) hMN
      have e2 := hmin N (by omega) hlt
      linarith
    · have e1 := hr m' hm' (by omega)
      have e2 := hmax N hlt
      linarith
  · -- the next circle `m + M` has records `m` (lowest) and `M` (highest)
    have ht' := (hc.stepBelow hb).twoStep h0 h1
    have hmin := ht'.smallest.2
    have hmax := ht'.largest.2.1
    rcases hr with hr | hr
    · have e1 := hr m hm (by omega)
      have e2 := hmin N (by omega) hlt
      linarith
    · have e1 := hr M (by omega) hMN
      have e2 := hmax N hlt
      linarith

/-- **Comma space is the set of record circles.** -/
theorem commaSpace_iff_isRecord (hirr : Irrational α) (h0 : 0 < α) (h1 : α < 1) {N : ℕ}
    (hN : 2 ≤ N) : (∃ D m d m' d', CommaSpace α N D m d m' d') ↔ IsRecord α N :=
  ⟨fun ⟨_, _, _, _, _, hc⟩ => hc.isRecord hirr h0 h1, IsRecord.commaSpace hirr h0 h1 hN⟩

/-- A `TwoStep` state is exactly a Farey bracket `d/m < α < d'/m'`, with the circle its
mediant. -/
theorem twoStep_iff_isFarey {m d m' d' : ℕ} :
    TwoStep α (m + m') (d + d') m d m' d' ↔
      Real.Hurwitz.IsFarey α d m d' m' := by
  constructor
  · intro h
    have hm : (0 : ℝ) < m := by exact_mod_cast h.hm
    have hm' : (0 : ℝ) < m' := by exact_mod_cast h.hm'
    refine ⟨by exact_mod_cast h.hm, by exact_mod_cast h.hm', ?_, ?_, ?_⟩
    · have := TwoStep.hu_cross h
      zify at this
      linear_combination this
    · push_cast
      rw [div_lt_iff₀ hm]
      linarith [h.above]
    · push_cast
      rw [lt_div_iff₀ hm']
      linarith [h.below]
  · intro h
    have hm0 : 0 < m := by exact_mod_cast h.q_pos
    have hm0' : 0 < m' := by exact_mod_cast h.s_pos
    have hm : (0 : ℝ) < m := by exact_mod_cast hm0
    have hm' : (0 : ℝ) < m' := by exact_mod_cast hm0'
    have hl := h.left
    have hr := h.right
    push_cast at hl hr
    rw [div_lt_iff₀ hm] at hl
    rw [lt_div_iff₀ hm'] at hr
    refine ⟨rfl, rfl, hm0, hm0', ?_, by linarith, by linarith⟩
    have hdet := h.det
    zify
    linear_combination hdet

/-- **Comma space is the set of Farey brackets of `α`.** A state of comma space is a Farey
bracket `d/m < α < d'/m'` (in Mathlib's sense), and every Farey bracket with natural
numerators is a state of comma space, with circle `N = m + m'` and `D = d + d'`. -/
theorem commaSpace_iff_isFarey (h0 : 0 < α) (h1 : α < 1) {N D m d m' d' : ℕ} :
    CommaSpace α N D m d m' d' ↔
      Real.Hurwitz.IsFarey α d m d' m' ∧ N = m + m' ∧ D = d + d' := by
  constructor
  · intro hc
    have ht := hc.twoStep h0 h1
    obtain ⟨hN, hD⟩ := And.intro ht.hN ht.hD
    subst hN hD
    exact ⟨twoStep_iff_isFarey.1 ht, rfl, rfl⟩
  · rintro ⟨hf, rfl, rfl⟩
    exact TwoStep.toCommaSpace h0 h1 _ _ _ _ _ _ (twoStep_iff_isFarey.2 hf)

/-- **For the fifth**: the comma space of the fifth is exactly its record circles, so
`orbit.py`'s search for record returns toward 1/1 from above, together with the same
search from below, finds every circle of comma space and nothing else. -/
theorem commaSpace_fifth_iff_isRecord {N : ℕ} (hN : 2 ≤ N) :
    (∃ D m d m' d', CommaSpace (logb 2 (3 / 2)) N D m d m' d') ↔
      IsRecord (logb 2 (3 / 2)) N :=
  commaSpace_iff_isRecord log2_fifth_irrational log2_fifth_pos log2_fifth_lt_one hN

end TuningLean
