-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveFifthModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)
open private product_contract iterate_constant coeff_eq_of_dvd from
  D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix

open private iterate_normal iterate_top Agree from
  D5.S1.Recurrence.Residue.IterateProductTwentyFiveModFive

private theorem a396798_series_eq : A396798.series = generatingSeries := rfl

/-- Stabilization using the contraction lemmas from ThreeFourIterateProductModSix. -/
private theorem a396798_source_spec :
    (constantCoeff A396798.series = 0 ∧ A396798.series = A396798.step A396798.series) ∧
      ∀ A : PowerSeries ℤ, constantCoeff A = 0 ∧ A = A396798.step A →
        A = A396798.series := by
  let approx : ℕ → PowerSeries ℤ := fun d => A396798.step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = A396798.step (approx d) :=
    Function.iterate_succ_apply' A396798.step d 0
  have zero_approx (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      change constantCoeff (X + iterate (approx d) 4 * iterate (approx d) 5) = 0
      simp [iterate_constant _ ih]
  have agree_approx {d e : ℕ} (h : d ≤ e) :
      (X : PowerSeries ℤ) ^ d ∣ approx d - approx e := by
    induction d generalizing e with
    | zero => simp
    | succ d ih =>
      cases e with
      | zero => omega
      | succ e =>
        rw [approx_succ, approx_succ]
        exact product_contract (zero_approx d) (zero_approx e) (ih (by omega)) 4 5
  have agree_series (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A396798.series - approx d := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    simpa only [map_sub, sub_eq_zero, A396798.series, coeff_mk] using
      coeff_eq_of_dvd (agree_approx (by omega : n + 1 ≤ d)) (Nat.lt_succ_self n)
  have zero_series : constantCoeff A396798.series = 0 := by
    rw [← coeff_zero_eq_constantCoeff,
      coeff_eq_of_dvd (agree_series 1) (by omega : 0 < 1), coeff_zero_eq_constantCoeff]
    exact zero_approx 1
  have fixed_series : A396798.series = A396798.step A396798.series := by
    ext n
    have ha := coeff_eq_of_dvd (agree_series (n + 2)) (by omega : n < n + 2)
    rw [approx_succ] at ha
    exact ha.trans (coeff_eq_of_dvd
      (product_contract zero_series (zero_approx (n + 1)) (agree_series (n + 1)) 4 5)
      (by omega : n < (n + 1) + 1)).symm
  refine ⟨⟨zero_series, fixed_series⟩, ?_⟩
  rintro A ⟨zero_A, fixed_A⟩
  have agree_every_degree (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A - A396798.series := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h : (X : PowerSeries ℤ) ^ (d + 1) ∣
          A396798.step A - A396798.step A396798.series :=
        product_contract zero_A zero_series ih 4 5
      simpa only [← fixed_A, ← fixed_series] using h
  ext n
  exact coeff_eq_of_dvd (agree_every_degree (n + 1)) (Nat.lt_succ_self n)

private theorem a396798_linear_quadratic
    (hzero : constantCoeff A396798.series = 0)
    (hfixed : A396798.series = A396798.step A396798.series) :
    coeff 1 A396798.series = 1 ∧ coeff 2 A396798.series = 1 := by
  have hone : coeff 1 A396798.series = 1 := by
    have h := congrArg (coeff 1) hfixed
    change coeff 1 A396798.series =
      coeff 1 (X + iterate A396798.series 4 * iterate A396798.series 5) at h
    simpa only [map_add, coeff_one_X, coeff_one_mul,
      iterate_constant _ hzero, mul_zero, zero_mul, add_zero] using h
  refine ⟨hone, ?_⟩
  have h := congrArg (coeff 2) hfixed
  change coeff 2 A396798.series =
    coeff 2 (X + iterate A396798.series 4 * iterate A396798.series 5) at h
  have pairs : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  have h4 := iterate_normal hzero hone 4
  have h5 := iterate_normal hzero hone 5
  simpa [coeff_mul, coeff_X, pairs, coeff_zero_eq_constantCoeff, h4.1, h4.2, h5.1, h5.2] using h

private theorem a396798_fourth_mod_eight
    (hzero : constantCoeff A396798.series = 0)
    (hone : coeff 1 A396798.series = 1)
    (htwo : coeff 2 A396798.series = 1) :
    (iterate A396798.series 4).map (Int.castRingHom (ZMod 8)) = X + C 4 * X ^ 2 := by
  have hnormal := iterate_normal hzero hone 4
  have hagree : Agree 2 A396798.series X := by
    intro n hn
    interval_cases n
    · simpa only [coeff_zero_eq_constantCoeff, constantCoeff_X] using hzero
    · simpa only [coeff_one_X] using hone
  have hfour : coeff 2 (iterate A396798.series 4) = 4 := by
    have h := iterate_top (by omega : 1 < 2) hzero constantCoeff_X
      hone coeff_one_X hagree 4
    simpa [iterate, htwo, coeff_X] using h
  ext n
  rw [coeff_map]
  by_cases hn : 2 < n
  · have h := D5.S1.Recurrence.Residue.IterateProductFourFiveFourthModEight.result n hn
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [a396798_series_eq]
    simpa [coeff_C_mul, coeff_X, coeff_X_pow, show n ≠ 1 by omega,
      show n ≠ 2 by omega] using hz
  · interval_cases n
    · simp [coeff_zero_eq_constantCoeff, hnormal.1]
    · simp [hnormal.2, coeff_C_mul, coeff_X_pow]
    · simp [hfour, coeff_C_mul, coeff_X, coeff_X_pow]

private theorem a396798_fifth_mod_eight (hzero : constantCoeff A396798.series = 0)
    (hone : coeff 1 A396798.series = 1) (n : ℕ) :
    coeff n ((iterate A396798.series 5).map (Int.castRingHom (ZMod 8))) =
      if n = 0 then 0 else if n = 1 then 1 else
        if (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 3 then 5 else 1 := by
  have hnormal := iterate_normal hzero hone 5
  rw [coeff_map]
  by_cases hn : 1 < n
  · have h := D5.S1.Recurrence.Residue.IterateProductFourFiveFifthModEight.result n hn
    rw [← a396798_series_eq] at h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_one, sub_eq_zero] at hz
    simpa only [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1),
      Int.coe_castRingHom] using hz
  · interval_cases n
    · simp [coeff_zero_eq_constantCoeff, hnormal.1]
    · simp [hnormal.2]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨hzero, hfixed⟩ := a396798_source_spec.1
  obtain ⟨hone, htwo⟩ := a396798_linear_quadratic hzero hfixed
  let toMod8 := Int.castRingHom (ZMod 8)
  let fifth := (iterate A396798.series 5).map toMod8
  have hmod : A396798.series.map toMod8 = X + (X + C 4 * X ^ 2) * fifth := by
    change A396798.series =
      X + iterate A396798.series 4 * iterate A396798.series 5 at hfixed
    simpa only [map_add, map_mul, map_X, a396798_fourth_mod_eight hzero hone htwo, fifth, toMod8]
      using congrArg (fun A : PowerSeries ℤ => A.map toMod8) hfixed
  have hcoeff : ((coeff (R := ℤ) n A396798.series : ℤ) : ZMod 8) =
      coeff (n - 1) fifth + 4 * coeff (n - 2) fifth := by
    have shiftOne : coeff n (X * fifth) = coeff (n - 1) fifth := by
      rw [← pow_one (X : PowerSeries (ZMod 8)), coeff_X_pow_mul', ite_eq_left (by omega : 1 ≤ n)]
    have h := congrArg (coeff n) hmod
    rw [coeff_map, map_add, coeff_X, ite_eq_right (by omega : n ≠ 1), zero_add,
      add_mul, map_add, shiftOne,
      mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hn] at h
    exact h
  have hresidue : ((coeff (R := ℤ) n A396798.series : ℤ) : ZMod 8) =
      if (n - 2) % 4 < 2 then 1 else 5 := by
    rw [hcoeff, a396798_fifth_mod_eight hzero hone, a396798_fifth_mod_eight hzero hone]
    by_cases hsmall : n < 4
    · interval_cases n <;> decide
    · have hbound := Nat.mod_lt (n - 2) (by decide : 0 < 4)
      interval_cases h : (n - 2) % 4 <;>
        simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_ofNat, hresidue, sub_self]
