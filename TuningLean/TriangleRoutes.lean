import Mathlib
import TuningLean.Routes
import TuningLean.Triangle

/-!
# The tuning sequences in the comma triangle

`Triangle.lean` places a circle by three shares of the comma, with one size of octave for
the whole keyboard. A tuning sequence on a piano folds through particular octaves, each with
its own stretch (`Routes.lean`). This file places the three sequences.

On any keyboard, in any tuning, the twelve 5ths on twelve neighbouring keys and the seven
octaves on the lowest seven share the comma (`comma_shares`). A sequence built of two chains
of rational 5ths chooses which seven octaves: the ones it folds through.

* `FifthRoute.shares`, `FifthRoute.gap_shares`, `FifthRoute.place`: **the fifth route**
  (Romantic Meantone on a piano). Its two gap 5ths and the seven octaves it folds through
  share the comma. Two of those octaves ease the first gap and five the second. On octaves
  all stretched alike it is the circle of that octave and its bridge, so it stands in the
  triangle.
* `OctavesRoute.shares`, `OctavesRoute.place`: **the octaves route** (Stretched Helmholtz on
  a piano). Its one gap 5th and the seven octaves it folds through share the comma. On
  octaves all stretched alike it is the triangle's side from the first corner to the corner
  of the octaves.
* `FourthRoute.shares`, `FourthRoute.wide_share`, `FourthRoute.place`: **the fourth route**
  (Baroque Clavitone on a piano) has a fourth share. Its 5th E3–B3 is wide by the stretch of
  one octave, and gives that much back. So on stretched octaves it stands off the triangle,
  by one octave's stretch: the first gap is the circle's, and the second takes one stretch
  more than the circle's.
-/

open Real Finset

namespace TuningLean

namespace Routes

open HybridMean

/-- **Nineteen shares of the comma, on any keyboard.** How far the twelve 5ths on twelve
neighbouring keys are narrow of pure, and how far the seven octaves on the lowest seven of
those keys are stretched, add up to the Pythagorean comma. -/
theorem comma_shares (p : ℤ → ℝ) (n : ℤ) :
    ∑ i ∈ range 12, (P - (p (n + i + 7) - p (n + i))) + ∑ k ∈ range 7, stretch p (n + k) =
      pyth := by
  rw [comma_shared]
  rfl

/-! ## The fifth route -/

/-- **Each gap's share on a piano**: its share on pure octaves, less the stretches of the
octaves that ease it. Two octaves ease the first gap, B3–B4 and B4–B5. Five ease the second,
C3–C4, C4–C5, C♯3–C♯4, C♯4–C♯5 and F4–F5. -/
theorem FifthRoute.gap_shares {X : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p) :
    P - (p 66 - p 59) = shareOne 1 X - (stretch p 59 + stretch p 71) ∧
      P - (p 72 - p 65) = shareTwo 1 X -
        (stretch p 48 + stretch p 60 + stretch p 49 + stretch p 61 + stretch p 65) := by
  rw [h.near_gap, h.far_gap, shareOne_eq, shareTwo_eq]
  constructor <;> ring

/-- **The fifth route's three shares.** On any piano, the two gap 5ths and the seven octaves
the route folds through share the comma. -/
theorem FifthRoute.shares {X : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p) :
    (stretch p 59 + stretch p 71 + stretch p 48 + stretch p 60 + stretch p 49 +
        stretch p 61 + stretch p 65) + (P - (p 66 - p 59)) + (P - (p 72 - p 65)) = pyth := by
  obtain ⟨e1, e2⟩ := h.gap_shares
  have hsum := shares_sum 1 X
  rw [e1, e2]
  unfold shareOct at hsum
  linarith

/-- **The fifth route stands in the triangle.** On octaves all stretched by `σ`, its two gap
5ths take the shares of the circle with that octave and the route's bridge, and the octaves
take seven stretches. -/
theorem FifthRoute.place {X σ : ℝ} {p : ℤ → ℝ} (h : FifthRoute X p)
    (hu : ∀ n, stretch p n = σ) :
    shareOct (1 + σ) = 7 * σ ∧ P - (p 66 - p 59) = shareOne (1 + σ) X ∧
      P - (p 72 - p 65) = shareTwo (1 + σ) X := by
  obtain ⟨e1, e2⟩ := h.uniform hu
  rw [e1, e2, shareOne_eq, shareTwo_eq]
  unfold shareOct
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## The octaves route -/

/-- **The octaves route's two shares.** On any piano, its one gap 5th and the seven octaves
the route folds through share the comma: F♯2–F♯3, F♯3–F♯4, C3–C4, C4–C5, C5–C6, B3–B4 and
B4–B5. The 5th F5–C6 is rational where it is tuned. -/
theorem OctavesRoute.shares {p : ℤ → ℝ} (h : OctavesRoute p) :
    (stretch p 42 + stretch p 54 + stretch p 48 + stretch p 60 + stretch p 72 +
        stretch p 59 + stretch p 71) + (P - (p 66 - p 59)) = pyth ∧ P - (p 84 - p 77) = 0 := by
  rw [h.near_gap, h.c6]
  unfold pyth
  constructor <;> ring

/-- **The octaves route is a side of the triangle.** On octaves all stretched by `σ`, its gap
5th takes the first gap's share of Stretched Helmholtz on that octave, which is all the
octaves leave, and its 5th F4–C5 takes nothing. -/
theorem OctavesRoute.place {σ : ℝ} {p : ℤ → ℝ} (h : OctavesRoute p)
    (hu : ∀ n, stretch p n = σ) :
    P - (p 66 - p 59) = shareOne (1 + σ) (helmX (1 + σ)) ∧
      P - (p 66 - p 59) = pyth - shareOct (1 + σ) ∧
      P - (p 72 - p 65) = shareTwo (1 + σ) (helmX (1 + σ)) := by
  obtain ⟨e1, e2⟩ := h.uniform hu
  rw [e1, e2, shareOne_eq, shareTwo_eq]
  unfold shareOct helmX pyth
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## The fourth route -/

/-- **The fourth route's fourth share.** Its 5th E3–B3 is wide by the stretch of the octave
B2–B3, so its share of the comma is that stretch, taken back. -/
theorem FourthRoute.wide_share {X : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p) :
    P - (p 59 - p 52) = -stretch p 47 := by
  rw [h.wide_fifth]
  ring

/-- **The fourth route's four shares.** On any piano, its two gap 5ths, its wide 5th and the
seven octaves the route folds through share the comma. -/
theorem FourthRoute.shares {X : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p) :
    (stretch p 47 + stretch p 57 + stretch p 69 + stretch p 46 + stretch p 58 +
        stretch p 52 + stretch p 63) + (P - (p 59 - p 52)) + (P - (p 64 - p 57)) +
      (P - (p 70 - p 63)) = pyth := by
  rw [h.wide_fifth, h.near_gap, h.far_gap]
  unfold pyth
  ring

/-- **The fourth route stands off the triangle by one octave's stretch.** On octaves all
stretched by `σ`, its first gap takes the share of the circle with that octave and the
route's bridge. Its wide 5th takes `σ` back, and its second gap takes that much more than
the circle's. -/
theorem FourthRoute.place {X σ : ℝ} {p : ℤ → ℝ} (h : FourthRoute X p)
    (hu : ∀ n, stretch p n = σ) :
    P - (p 59 - p 52) = -σ ∧ P - (p 64 - p 57) = shareOne (1 + σ) X ∧
      P - (p 70 - p 63) = shareTwo (1 + σ) X + σ := by
  obtain ⟨e1, e2, e3, -⟩ := h.uniform hu
  rw [e1, e2, e3, shareOne_eq, shareTwo_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Routes

end TuningLean
