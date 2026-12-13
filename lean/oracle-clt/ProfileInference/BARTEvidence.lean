import ProfileInference.BARTGaussian

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {J : Type} [Fintype J] (L : J → Leaf)

def evidence := ∏ j, (L j).factor
def likelihood (x : J → ℝ) := ∏ j, (L j).likelihood (x j)
abbrev prior := Measure.pi (fun j => (L j).prior)
abbrev posterior := Measure.pi (fun j => (L j).posterior)

theorem evidencePos : 0 < evidence L :=
  Finset.prod_pos fun j _ => (L j).factorPos

theorem likelihoodPos (x : J → ℝ) : 0 < likelihood L x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem integratedTree : ∫ x, likelihood L x ∂prior L = evidence L := by
  unfold likelihood prior
  rw [integral_fintype_prod_eq_prod (fun j => (L j).likelihood)]
  simp only [Leaf.integratedLeaf,evidence]

theorem integrableLikelihood : Integrable (likelihood L) (prior L) := by
  by_contra h
  exact (evidencePos L).ne' ((integratedTree L).symm.trans (integral_undef h))

theorem leafSet (l : Leaf) (s : Set ℝ) (ms : MeasurableSet s) :
    ∫ x in s, l.likelihood x ∂l.prior = l.factor * l.posterior.real s := by
  have e := l.posteriorIntegral (s.indicator 1)
  rw [integral_indicator_one ms] at e
  rw [← e,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ s <;> simp [h]

theorem rectangle (s : J → Set ℝ) (ms : ∀ j, MeasurableSet (s j)) :
    ∫ x in Set.univ.pi s, likelihood L x ∂prior L =
      evidence L * (posterior L).real (Set.univ.pi s) := by
  unfold prior likelihood posterior
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun j => (L j).likelihood),
    measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,evidence,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => leafSet _ _ (ms j)

def tilt (x : J → ℝ) := ENNReal.ofReal (likelihood L x / evidence L)

/-- Joint conditional distribution as a Bayes update of the product prior. -/
theorem jointPosterior :
    posterior L = (prior L).withDensity (tilt L) := by
  apply Measure.pi_eq
  intro s ms
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ (fun j _ => ms j))]
  have hi : IntegrableOn (fun x => likelihood L x / evidence L) (Set.univ.pi s) (prior L) :=
    ((integrableLikelihood L).div_const _).integrableOn
  have hn (x) : 0 ≤ likelihood L x / evidence L :=
    (div_pos (likelihoodPos L x) (evidencePos L)).le
  unfold tilt
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    integral_div,rectangle L s ms,mul_div_cancel_left₀ _ (evidencePos L).ne',
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),posterior,Measure.pi_pi]

theorem bayesIntegral (f : (J → ℝ) → ℝ) :
    (∫ x, likelihood L x * f x ∂prior L) = evidence L * ∫ x, f x ∂posterior L := by
  have m : Measurable (tilt L) := by unfold tilt likelihood Leaf.likelihood; fun_prop
  rw [jointPosterior,integral_withDensity_eq_integral_toReal_smul m
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h := evidencePos L
  rw [tilt,ENNReal.toReal_ofReal (div_pos (likelihoodPos L x) h).le,smul_eq_mul]
  field_simp

abbrev draws (K : Type) [Fintype K] := Measure.pi (fun _ : K => Leaf.standard)
def update (z : J → ℝ) := fun j => (L j).draw (z j)

theorem sampleLeaves : MeasurePreserving (update L) (draws J) (posterior L) :=
  measurePreserving_pi _ _ (fun j => (L j).gaussianUpdate)

end
end CausalEconometrics.BART
