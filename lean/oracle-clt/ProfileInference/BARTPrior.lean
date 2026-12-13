import ProfileInference.BARTForest
import ProfileInference.BARTGamma

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {A D : Type} [MeasurableSpace A] [MeasurableSpace D]

structure Valid (f : A → ℝ) : Prop where
  meas : Measurable f
  range : ∀ a, f a ∈ Set.Icc 0 1

namespace Valid
variable {f g : A → ℝ}

theorem mul (h : Valid f) (k : Valid g) : Valid (fun a => f a * g a) :=
  ⟨h.meas.mul k.meas, fun a => ⟨mul_nonneg (h.range a).1 (k.range a).1,
    (mul_le_of_le_one_right (h.range a).1 (k.range a).2).trans (h.range a).2⟩⟩

theorem comp (h : Valid f) {d : D → A} (m : Measurable d) : Valid (fun x => f (d x)) :=
  ⟨h.meas.comp m,fun x => h.range (d x)⟩

theorem integrable (h : Valid f) (μ : Measure A) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound h.meas.aestronglyMeasurable 1 (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.range a).1]
    exact (h.range a).2)

theorem average (μ : Measure A) [IsProbabilityMeasure μ] (h : ∀ a, f a ∈ Set.Icc 0 1) :
    (∫ a, f a ∂μ) ∈ Set.Icc 0 1 := by
  refine ⟨integral_nonneg (fun a => (h a).1),?_⟩
  simpa using integral_mono_of_nonneg (f := f) (ae_of_all μ fun a => (h a).1)
    (integrable_const (1 : ℝ)) (ae_of_all μ fun a => (h a).2)

theorem marginal {u : D → A → ℝ} (h : Valid (Function.uncurry u))
    (μ : Measure A) [IsProbabilityMeasure μ] : Valid (fun d => ∫ a, u d a ∂μ) :=
  ⟨h.meas.stronglyMeasurable.integral_prod_right.measurable,
    fun d => average μ (fun a => h.range (d,a))⟩

end Valid

namespace Block
variable {I S : Type} [Fintype I] (B : Block I S)

structure State where
  shape : S
  value : B.labels shape → ℝ

def tree (s : S) (x : B.labels s → ℝ) : B.State := ⟨s,x⟩

instance : MeasurableSpace B.State := ⨅ s, MeasurableSpace.map (B.tree s) inferInstance

@[fun_prop]
theorem measurable_tree (s : S) : Measurable (B.tree s) :=
  fun _ h => MeasurableSpace.measurableSet_iInf.mp h s

theorem sections {f : B.State → A} (h : ∀ s, Measurable (fun x => f (B.tree s x))) :
    Measurable f := fun _ m => MeasurableSpace.measurableSet_iInf.mpr fun s => h s m

def predict (i : I) (u : B.State) := u.value (B.route u.shape i)

@[fun_prop]
theorem measurable_predict (i : I) : Measurable (B.predict i) :=
  B.sections fun s => measurable_pi_apply (B.route s i)

theorem shapeEvent (s : S) : MeasurableSet {u : B.State | u.shape = s} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro t
  change MeasurableSet { _x : (B.labels t → ℝ) | t = s }
  by_cases h : t = s <;> simp [h]

variable [Fintype S]

def treePrior := ∑ s, ENNReal.ofReal (B.mass s) • (prior (B.leaves s)).map (B.tree s)

theorem proper (p : ∑ s, B.mass s = 1) : IsProbabilityMeasure B.treePrior where
  measure_univ := by
    simp only [treePrior,sum_apply,smul_apply,smul_eq_mul,
      Measure.map_apply (B.measurable_tree _) MeasurableSet.univ,Set.preimage_univ,
      measure_univ,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (B.positive i).le),
      p, ENNReal.ofReal_one]

theorem mixture {f : B.State → ℝ} (h : Valid f) :
    ∫ u, f u ∂B.treePrior = ∑ s, B.mass s * ∫ x, f (B.tree s x) ∂prior (B.leaves s) := by
  unfold treePrior
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro s _
    rw [integral_smul_measure,integral_map (B.measurable_tree s).aemeasurable
      h.meas.aestronglyMeasurable,ENNReal.toReal_ofReal (B.positive s).le,smul_eq_mul]
  intro s _
  exact (h.integrable _).smul_measure ENNReal.ofReal_ne_top

end Block

end
end CausalEconometrics.BART
