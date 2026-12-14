import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-- The raw moments of the normalized Hermite functional in Chammam, §4. -/
noncomputable def ChammamHermiteIndexTarget.moment (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    (Nat.factorial n : ℝ) / ((4 : ℝ) ^ (n / 2) * (Nat.factorial (n / 2) : ℝ))
  else 0

noncomputable def ChammamHermiteIndexTarget.series : PowerSeries ℝ :=
  PowerSeries.mk ChammamHermiteIndexTarget.moment

/-- The ordinary formal real Cauchy power, extended from the monomial basis. -/
noncomputable def ChammamHermiteIndexTarget.cauchyPower (s : ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (Polynomial.basisMonomials ℝ).constr ℝ (fun n =>
    PowerSeries.coeff n
      ((PowerSeries.exp ℝ).subst (s • PowerSeries.logOf ChammamHermiteIndexTarget.series)))

def ChammamHermiteIndexTarget.positivitySet : Set ℝ :=
  {s | 0 ≤ s ∧ ∀ p : Polynomial ℝ, 0 ≤ ChammamHermiteIndexTarget.cauchyPower s (p ^ 2)}

noncomputable def ChammamHermiteIndexTarget.positivityIndex : EReal :=
  sSup ((fun s : ℝ => (s : EReal)) '' ChammamHermiteIndexTarget.positivitySet)

def ChammamHermiteIndexTarget.positiveDefinitenessSet : Set ℝ :=
  {s | 0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
    0 < ChammamHermiteIndexTarget.cauchyPower s (p ^ 2)}

/-- Chammam, printed p. 9, Question 7.2. All three answers follow from these equalities. -/
def wishpool_target_prop : Prop :=
  ChammamHermiteIndexTarget.positivityIndex = (2 : EReal) ∧
  ChammamHermiteIndexTarget.positivitySet = Set.Icc 0 2 ∧
  ChammamHermiteIndexTarget.positiveDefinitenessSet = Set.Ioc 0 2
