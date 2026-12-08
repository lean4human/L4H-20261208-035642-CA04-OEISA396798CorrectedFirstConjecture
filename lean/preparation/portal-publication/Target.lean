import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Ring.Int.Defs

open PowerSeries

/-- The zeroth compositional iterate is X. Each successor substitutes A for X. -/
noncomputable def A396798.iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => (A396798.iterate A k).subst A

/-- The right-hand side of OEIS A396798, formula (1.a). -/
noncomputable def A396798.step (A : PowerSeries ℤ) : PowerSeries ℤ :=
  X + A396798.iterate A 4 * A396798.iterate A 5

/-- The integral fixed point, taking each coefficient after it has stabilized. -/
noncomputable def A396798.series : PowerSeries ℤ :=
  mk fun n => coeff n (A396798.step^[n + 1] 0)

/-- The coefficients of A have residues 1, 1, 5, 5 from degree two. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (8 : ℤ) ∣ coeff n A396798.series - (if (n - 2) % 4 < 2 then (1 : ℤ) else 5)
