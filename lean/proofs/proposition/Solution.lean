-- trureturing-ref: 36d08f2647d42bd3aa000dcbd533765ae16f0fcf
import Target
import D5.S3.Analytic.ChammamHermiteIndex

open D5.S3.Analytic.ChammamCauchyPositivity
open D5.S3.Analytic.ChammamHermiteIndex (hermiteFunctional chammam_q7_2)

private theorem chammam_target_series_eq :
    ChammamHermiteIndexTarget.series = series hermiteFunctional := by
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (PowerSeries.mk ChammamHermiteIndexTarget.moment) =
    PowerSeries.coeff n (PowerSeries.mk (moment hermiteFunctional))
  simp only [PowerSeries.coeff_mk]
  change ChammamHermiteIndexTarget.moment n = hermiteFunctional (Polynomial.X ^ n)
  obtain ⟨hEven, hOdd, _⟩ := chammam_q7_2
  by_cases h : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simpa only [ChammamHermiteIndexTarget.moment, if_pos hmod, hdiv] using (hEven k).symm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simpa only [ChammamHermiteIndexTarget.moment, if_neg hmod] using (hOdd k).symm

private theorem chammam_target_cauchyPower_eq (s : ℝ) :
    ChammamHermiteIndexTarget.cauchyPower s = (cauchyPower hermiteFunctional s).val := by
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  have hBasis : Polynomial.basisMonomials ℝ n = (Polynomial.X : Polynomial ℝ) ^ n := by
    rw [Polynomial.coe_basisMonomials]
    change Polynomial.monomial n (1 : ℝ) = Polynomial.X ^ n
    rw [Polynomial.monomial_one_right_eq_X_pow]
  rw [hBasis]
  calc
    ChammamHermiteIndexTarget.cauchyPower s (Polynomial.X ^ n) =
        PowerSeries.coeff n ((PowerSeries.exp ℝ).subst
          (s • PowerSeries.logOf ChammamHermiteIndexTarget.series)) := by
      rw [← hBasis]
      simpa only [ChammamHermiteIndexTarget.cauchyPower] using
        ((Polynomial.basisMonomials ℝ).constr_basis ℝ (fun k =>
          PowerSeries.coeff k ((PowerSeries.exp ℝ).subst
            (s • PowerSeries.logOf ChammamHermiteIndexTarget.series))) n)
    _ = (cauchyPower hermiteFunctional s).val (Polynomial.X ^ n) := by
      have hCoeff : PowerSeries.coeff n (series (cauchyPower hermiteFunctional s)) =
          (cauchyPower hermiteFunctional s).val (Polynomial.X ^ n) :=
        PowerSeries.coeff_mk _ _
      rw [series_cauchyPower, ← chammam_target_series_eq] at hCoeff
      exact hCoeff

/-- Transport the three answer clauses from the fixed Trureturing theorem. -/
theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨_, _, hSet, hIndex, hStrict⟩ := chammam_q7_2
  have hPositivity : ChammamHermiteIndexTarget.positivitySet = Ip hermiteFunctional := by
    ext s
    change (0 ≤ s ∧ ∀ p : Polynomial ℝ,
        0 ≤ ChammamHermiteIndexTarget.cauchyPower s (p ^ 2)) ↔
      (0 ≤ s ∧ ∀ p : Polynomial ℝ, 0 ≤ (cauchyPower hermiteFunctional s).val (p ^ 2))
    rw [chammam_target_cauchyPower_eq]
  have hTargetIndex : ChammamHermiteIndexTarget.positivityIndex = (2 : EReal) := by
    simpa only [ChammamHermiteIndexTarget.positivityIndex, J, hPositivity] using hIndex
  refine ⟨hTargetIndex, hPositivity.trans hSet, ?_⟩
  calc
    ChammamHermiteIndexTarget.positiveDefinitenessSet =
        {s : ℝ | 0 < s ∧ ∀ p : Polynomial ℝ,
          p ≠ 0 → 0 < (cauchyPower hermiteFunctional s).val (p ^ 2)} := by
      ext s
      change (0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
          0 < ChammamHermiteIndexTarget.cauchyPower s (p ^ 2)) ↔
        (0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
          0 < (cauchyPower hermiteFunctional s).val (p ^ 2))
      rw [chammam_target_cauchyPower_eq]
    _ = Set.Ioc 0 2 := hStrict
