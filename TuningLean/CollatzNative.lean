import Mathlib
import TuningLean.CollatzEven

/-!
# Longer checks, made by compiled evaluation

`Collatz.lean` and `CollatzMirror.lean` check the low starts with Lean's kernel. That adds
no axiom, but reaches only about a hundred thousand starts. This file makes the two longer
checks that the 15601 circle needs, by compiled evaluation (`native_decide`).

**Each of those two checks adds an axiom of its own**, stating that the check evaluated to
true. `#print axioms` lists them as `checksToM_5077797._native.native_decide.ax_1_1` and
`checksTo_80497517._native.native_decide.ax_1_1`. A theorem that uses one trusts the Lean
compiler and runtime to have evaluated the check correctly, and not the kernel alone. For
that reason this file is **not imported by `TuningLean.lean`** and is not part of the
default build. Build it with `lake build TuningLean.CollatzNative` (about five minutes).

* `checksToM_5077797`: every start below 5,077,797 falls into one of the three known cycles
  of `3n - 1`.
* `mirrorConjectureBelow_15601'`, `odd_cycle_ge_15601M`: so the mirror conjecture holds for
  circles of fewer than 15,601 links, and a cycle of `3n - 1` other than the three known has
  at least 15,601 odd steps.
* `no_circle_665`: so no circle of 665 5ths over 389 octaves closes over. With
  `no_circle_12`, `no_circle_53` and `no_circle_359`, beats temper out none of the commas
  of this project's circles.
* `checksTo_80497517`: every start below 80,497,517 reaches 1.
* `circleConjectureBelow_15601'`, `odd_cycle_ge_15601`: so the circle conjecture holds for
  circles of fewer than 15,601 links, and a Collatz cycle other than `1, 4, 2` has at least
  15,601 odd steps.
-/

namespace TuningLean

namespace Collatz

/-! ## The mirror side -/

/-- Every start below 5,077,797 falls into a known cycle of `3n - 1`. Compiled
evaluation. -/
theorem checksToM_5077797 : ChecksToM 5077797 :=
  checksToM_one.extend (f := 2000) (lo := 0) (c := 5077796) (by native_decide)

set_option exponentiation.threshold 2000 in
/-- **The mirror conjecture holds for circles of fewer than 15,601 links.** -/
theorem mirrorConjectureBelow_15601' : MirrorConjectureBelow 15601 :=
  mirrorConjectureBelow_15601 checksToM_5077797

set_option exponentiation.threshold 2000 in
/-- **A cycle of `3n - 1` other than the three known has at least 15,601 odd steps.** -/
theorem odd_cycle_ge_15601M {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ∉ knownM) (hk : 0 < k)
    (h : nextOddM^[k] o = o) : 15601 ≤ k :=
  odd_cycle_longM (by norm_num) checksToM_5077797 twoStep_15601 (by norm_num) ho ho1 hk h

set_option exponentiation.threshold 2000 in
/-- **No circle of 665 5ths over 389 octaves closes over.** -/
theorem no_circle_665 {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, i < 665 → 1 ≤ a i)
    (hl : lift a 665 = 665 + 389) : ¬ClosesOver 665 a n := by
  intro hc
  have hn := mirrorConjectureBelow_15601' 665 a n (by norm_num) (by norm_num) ha hc
  have h := hc.lift_lt_of_known (by norm_num) ha hn (D := 389) (by norm_num)
  omega

/-! ## The Collatz side -/

/-- No positive start is below 1. -/
theorem checksTo_one : ChecksTo 1 := fun n hn hlt => by omega

/-- Every start below 80,497,517 reaches 1. Compiled evaluation. -/
theorem checksTo_80497517 : ChecksTo 80497517 :=
  checksTo_one.extend (f := 2000) (lo := 0) (c := 80497516) (by native_decide)

set_option exponentiation.threshold 30000 in
/-- **The circle conjecture holds for circles of fewer than 15,601 links.** -/
theorem circleConjectureBelow_15601' : CircleConjectureBelow 15601 :=
  circleConjectureBelow_15601 checksTo_80497517

set_option exponentiation.threshold 30000 in
/-- **A Collatz cycle other than `1, 4, 2` has at least 15,601 odd steps.** -/
theorem odd_cycle_ge_15601 {o k : ℕ} (ho : o % 2 = 1) (ho1 : o ≠ 1) (hk : 0 < k)
    (h : nextOdd^[k] o = o) : 15601 ≤ k :=
  odd_cycle_long (by norm_num) checksTo_80497517 twoStep_15601 (by norm_num) ho ho1 hk h

end Collatz

end TuningLean
