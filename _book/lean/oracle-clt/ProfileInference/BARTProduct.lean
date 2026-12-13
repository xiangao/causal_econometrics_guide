import ProfileInference.BARTPrior

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {J A : Type} [Fintype J] [DecidableEq J] [MeasurableSpace A]

omit [Fintype J] in
theorem measurable_replace {E : Type} [MeasurableSpace E] {f : E → J → A} {g : E → A}
    (hf : Measurable f) (hg : Measurable g) (k : J) :
    Measurable (fun x => Function.update (f x) k (g x)) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = k
  · simpa [h] using hg
  simp_rw [Function.update_of_ne h]
  exact (measurable_pi_apply j).comp hf

abbrev independent (J : Type) [Fintype J] (μ : Measure A) := Measure.pi (fun _ : J => μ)

variable (μ : Measure A) [IsProbabilityMeasure μ] (k : J)

/-- Replacing one coordinate by a fresh draw preserves a product law. -/
theorem refresh : MeasurePreserving (fun p : (J → A) × A => Function.update p.1 k p.2)
    ((independent J μ).prod μ) (independent J μ) := by
  have m := measurable_replace (A := A) (E := (J → A) × A) measurable_fst measurable_snd k
  refine ⟨m, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := fun j => if j = k then Set.univ else s j
  have e : (fun p : (J → A) × A => Function.update p.1 k p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi t) ×ˢ s k := by
    ext p
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h k⟩
      by_cases hj : j = k
      · simp [t,hj]
      simpa [t,hj] using h j
    rintro ⟨h,hk⟩ j
    by_cases hj : j = k
    · subst j; simpa using hk
    simpa [t,hj] using h j
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs),e,Measure.prod_prod,
    independent,Measure.pi_pi,← Finset.prod_erase_mul _ (fun i => μ (s i)) (Finset.mem_univ k),
    ← Finset.prod_erase_mul _ (fun i => μ (t i)) (Finset.mem_univ k)]
  simp only [show t k = Set.univ by simp [t],measure_univ,mul_one]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [t,(Finset.mem_erase.mp hi).1]

theorem integrateSlot {f : (J → A) → ℝ} (h : Valid f) :
    ∫ x, f x ∂independent J μ =
      ∫ x, ∫ u, f (Function.update x k u) ∂μ ∂independent J μ := by
  have law := refresh μ k
  have eq := integral_map (μ := (independent J μ).prod μ) law.measurable.aemeasurable h.meas.aestronglyMeasurable
  rw [law.map_eq] at eq
  exact eq.trans (integral_prod _ ((h.comp law.measurable).integrable _))

end
end CausalEconometrics.BART
