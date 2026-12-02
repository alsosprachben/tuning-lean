import Mathlib

/-!
# Circle coverage: the notes a circle reaches

The article *Equal Pythagorean Temperament* stacks an interval of `n` steps in an octave of
`N` notes. After `i` intervals the circle has risen `i n` steps: `⌊i n / N⌋` octaves, and the
note `i n mod N` within the octave. So the octaves and the note are the quotient and the
remainder of one division (`octave_add_note`). The note is counted, not measured.

The article's *Circle Coverage* says how many of the `N` notes the circle reaches: the
denominator of `n / N` in lowest terms, which is `N / gcd N n`. It reaches every note
exactly when `gcd N n = 1`.

* `reached_iff`: the notes reached are the multiples of `gcd N n` below `N`.
* `coverage`: so the circle reaches `N / gcd N n` notes.
* `covers_iff_coprime`: it reaches every note exactly when `n` and `N` have no common
  factor.
* `note_add_period`, `note_injective`: after `N / gcd N n` intervals the circle repeats, and
  before that no note is reached twice.
* `coverage_twelve`: the circles of the article's table. In an octave of 12 notes the
  octave reaches 1 note, the 5th and the 4th all 12, the major third 3, the minor third 4,
  the whole tone 6, and the semitone all 12.

This is the classical fact that `n` has order `N / gcd N n` in the whole numbers modulo `N`.
`CollatzCoverage.lean` shows that the same common factor governs whether a circle closes by
beats.
-/

namespace TuningLean

namespace Coverage

/-- The note reached by `i` intervals of `n` steps, in an octave of `N` notes. -/
def note (N n i : ℕ) : ℕ := i * n % N

theorem note_lt {N : ℕ} (hN : 0 < N) (n i : ℕ) : note N n i < N := Nat.mod_lt _ hN

/-- **The octaves and the note are the quotient and the remainder of one division.** -/
theorem octave_add_note (N n i : ℕ) : N * (i * n / N) + note N n i = i * n :=
  Nat.div_add_mod (i * n) N

/-- **Which notes are reached**: the multiples of `gcd N n` below `N`. -/
theorem reached_iff {N n t : ℕ} (hN : 0 < N) :
    (∃ i, note N n i = t) ↔ t < N ∧ Nat.gcd N n ∣ t := by
  unfold note
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.mod_lt _ hN, (Nat.dvd_mod_iff (Nat.gcd_dvd_left N n)).mpr
      (Dvd.dvd.mul_left (Nat.gcd_dvd_right N n) i)⟩
  · rintro ⟨ht, s, rfl⟩
    have hgpos : 0 < Nat.gcd N n := Nat.gcd_pos_of_pos_left n hN
    rcases Nat.lt_or_ge (Nat.gcd N n) N with hg | hg
    · obtain ⟨m, -, hm⟩ :=
        Nat.exists_mul_mod_eq_gcd (k := N) (n := n) (by rwa [Nat.gcd_comm])
      have hs : s < N := by
        by_contra hc
        have h1 : N ≤ s := by omega
        have h2 : s ≤ Nat.gcd N n * s := Nat.le_mul_of_pos_left s hgpos
        omega
      refine ⟨m * s, ?_⟩
      rw [show m * s * n = n * m * s by ring, Nat.mul_mod, hm, Nat.mod_eq_of_lt hs,
        Nat.gcd_comm n N, Nat.mod_eq_of_lt ht]
    · have hs : s = 0 := by
        by_contra h0
        have h1 : Nat.gcd N n ≤ Nat.gcd N n * s :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
        omega
      subst hs
      exact ⟨0, by simp⟩

/-- **A circle reaches every note exactly when its steps and the notes of the octave have
no common factor.** -/
theorem covers_iff_coprime {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (∀ t, t < N → ∃ i, note N n i = t) ↔ Nat.Coprime N n := by
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · exact Nat.dvd_one.mp ((reached_iff hN).mp (h 1 h1)).2
    · have hN1 : N = 1 := by omega
      subst hN1
      exact Nat.coprime_one_left n
  · intro hc t ht
    exact (reached_iff hN).mpr ⟨ht, by rw [hc.gcd_eq_one]; exact one_dvd t⟩

/-- **Circle coverage.** A circle of an interval of `n` steps, in an octave of `N` notes,
reaches `N / gcd N n` of the notes. -/
theorem coverage {N : ℕ} (hN : 0 < N) (n : ℕ) :
    ((Finset.range N).image (note N n)).card = N / Nat.gcd N n := by
  have hg : 0 < Nat.gcd N n := Nat.gcd_pos_of_pos_left n hN
  obtain ⟨N', hN'⟩ := Nat.gcd_dvd_left N n
  have hdiv : N / Nat.gcd N n = N' := Nat.div_eq_of_eq_mul_right hg hN'
  have hset : (Finset.range N).image (note N n) =
      (Finset.range N').image (fun s => Nat.gcd N n * s) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      obtain ⟨ht, s, hs⟩ := (reached_iff hN).mp ⟨i, rfl⟩
      refine ⟨s, ?_, hs.symm⟩
      have h1 : Nat.gcd N n * s < Nat.gcd N n * N' := by
        rw [← hN', ← hs]
        exact ht
      exact Nat.lt_of_mul_lt_mul_left h1
    · rintro ⟨s, hs, rfl⟩
      have ht : Nat.gcd N n * s < N := by
        calc Nat.gcd N n * s < Nat.gcd N n * N' := Nat.mul_lt_mul_of_pos_left hs hg
          _ = N := hN'.symm
      obtain ⟨i, hi⟩ := (reached_iff hN).mpr ⟨ht, Dvd.intro s rfl⟩
      refine ⟨i % N, Nat.mod_lt _ hN, ?_⟩
      unfold note at hi ⊢
      rw [Nat.mod_mul_mod]
      exact hi
  rw [hset, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hg h),
    Finset.card_range, hdiv]

/-- **After `N / gcd N n` intervals the circle repeats.** -/
theorem note_add_period (N n i : ℕ) : note N n (i + N / Nat.gcd N n) = note N n i := by
  unfold note
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_right N n
  have h : N / Nat.gcd N n * n = N * n' := by
    calc N / Nat.gcd N n * n = N / Nat.gcd N n * (Nat.gcd N n * n') := by rw [← hn']
      _ = N / Nat.gcd N n * Nat.gcd N n * n' := by ring
      _ = N * n' := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left N n)]
  rw [add_mul, h, Nat.add_mul_mod_self_left]

/-- **Before that, no note is reached twice.** -/
theorem note_injective {N : ℕ} (hN : 0 < N) (n : ℕ) {i j : ℕ} (hi : i < N / Nat.gcd N n)
    (hj : j < N / Nat.gcd N n) (h : note N n i = note N n j) : i = j :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_div_gcd hN h) hi hj

/-- **The circles of the article's table**, in an octave of 12 notes: the octave (12 steps)
reaches 1 note, the 5th (7) and the 4th (5) all 12, the major third (4) reaches 3, the minor
third (3) reaches 4, the whole tone (2) reaches 6, and the semitone (1) all 12. -/
theorem coverage_twelve :
    ((Finset.range 12).image (note 12 12)).card = 1 ∧
      ((Finset.range 12).image (note 12 7)).card = 12 ∧
      ((Finset.range 12).image (note 12 5)).card = 12 ∧
      ((Finset.range 12).image (note 12 4)).card = 3 ∧
      ((Finset.range 12).image (note 12 3)).card = 4 ∧
      ((Finset.range 12).image (note 12 2)).card = 6 ∧
      ((Finset.range 12).image (note 12 1)).card = 12 := by
  decide

end Coverage

end TuningLean
