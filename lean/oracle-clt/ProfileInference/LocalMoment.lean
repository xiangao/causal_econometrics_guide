import ProfileInference.LocalLaw

/-! A two-law comparison for any bounded statistic. Expanding a
nonnegative square avoids dividing by the path information. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}

theorem Score.second (hs : Score μ s) (t : ℝ) :
    ∫ z, tilt s t z ^ 2 ∂μ = 1 + t^2 * Var[s; μ] := by
  have e (z) : tilt s t z ^ 2 = (1 + 2*t*s z) + t^2*s z^2 := by unfold tilt; ring
  simp_rw [e]
  erw [integral_add ((integrable_const 1).add (hs.int.const_mul (2*t)))
    (hs.toTest.square.const_mul _),integral_add (integrable_const _) (hs.int.const_mul _),
    integral_const_mul,integral_const_mul,hs.center,hs.variance]
  simp

omit [IsProbabilityMeasure P] in
theorem likelihoodSecond (a : Sample P μ U) (hs : Score μ s) (h : ℝ) (n : ℕ) :
    (∫ ω, likelihood U s h n ω ^ 2 ∂P) = (1 + step h n ^ 2 * Var[s; μ])^n := by
  simp only [likelihood, ← Finset.prod_pow]
  rw [iidProduct a n (g := fun _ z => tilt s (step h n) z ^ 2)
    (fun _ => (hs.tilted _).meas.pow_const _)]
  simp [hs.second]

omit [IsProbabilityMeasure P] in
theorem likelihoodBound (a : Sample P μ U) (hs : Score μ s) (h : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ ω, likelihood U s h n ω ^ 2 ∂P) ≤ Real.exp (h^2*Var[s; μ]) := by
  rw [likelihoodSecond a hs]
  have v : 0 ≤ Var[s; μ] := variance_nonneg _ _
  have he : (n:ℝ)*(step h n ^ 2 * Var[s; μ]) = h^2 * Var[s; μ] := by
    have p : (0:ℝ) < n := by exact_mod_cast hn
    rw [step, div_pow, Real.sq_sqrt p.le]
    field_simp
  rw [← he,Real.exp_nat_mul,add_comm]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

private theorem squareComparison {L g : Ω → ℝ} (tl : Test L) (tg : Test g)
    (mean : ∫ ω, L ω ∂P = 1) (h : ℝ) :
    2*h*((∫ ω, L ω*g ω ∂P) - ∫ ω, g ω ∂P) ≤
      (∫ ω, L ω^2 ∂P) - 1 + h^2*(∫ ω, g ω^2 ∂P) := by
  have e : (∫ ω, 2*h*(L ω*g ω-g ω) ∂P) ≤
      ∫ ω, (L ω^2-2*L ω+1) + h^2*g ω^2 ∂P := by
    apply integral_mono (((tl.mul tg).int.sub tg.int).const_mul (2*h))
      (((tl.square.sub (tl.int.const_mul 2)).add (integrable_const 1)).add (tg.square.const_mul _))
    intro ω
    change 2*h*(L ω*g ω-g ω) ≤ (L ω^2-2*L ω+1) + h^2*g ω^2
    linarith only [sq_nonneg (L ω-1-h*g ω)]
  erw [integral_const_mul, integral_sub (tl.mul tg).int tg.int,
    integral_add ((tl.square.sub (tl.int.const_mul 2)).add (integrable_const 1))
      (tg.square.const_mul _),
    integral_add (tl.square.sub (tl.int.const_mul 2)) (integrable_const 1),
    integral_sub tl.square (tl.int.const_mul 2),integral_const_mul,mean,integral_const_mul] at e
  simp only [integral_const,probReal_univ,one_smul] at e
  linarith only [e]

theorem localComparison (a : Sample P μ U) (hs : Score μ s) (h : ℝ) :
    ∀ᶠ n in atTop, ∀ g : Ω → ℝ, Test g →
      2*h*((∫ ω, g ω ∂localLaw P U s h n) - ∫ ω, g ω ∂P) ≤
        Real.exp (h^2*Var[s; μ]) - 1 + h^2*(∫ ω, g ω^2 ∂P) := by
  filter_upwards [eventuallyLocal a hs h,eventually_gt_atTop 0] with n he hn
  intro g hg
  rw [he g]
  exact (squareComparison (likelihoodTest a hs.toTest h n) hg (likelihoodMean a hs h n) h).trans
    (by gcongr; exact likelihoodBound a hs h hn)

end
end CausalEconometrics.Efficiency
