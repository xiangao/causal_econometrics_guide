import ProfileInference.BLPExample

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

variable {i j : ℕ} {S T : Finset ℕ}

def restrict (h : S ⊆ T) (b : ↥T → Z) : ↥S → Z :=
  fun k => b ⟨k.1,h k.2⟩

theorem restrictMeas (h : S ⊆ T) : Measurable (restrict (Z := Z) h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- A statistic computed without record i. -/
def Avoid (U : ℕ → Ω → Z) (i : ℕ) (g : Ω → ℝ) :=
  ∃ T : Finset ℕ, i ∉ T ∧ ∃ f : (↥T → Z) → ℝ, Measurable f ∧
    g = f ∘ block U T

omit [IsProbabilityMeasure μ] in
theorem blockLaw (s : Sample P μ U) (hi : i ∉ T) :
    P.map (fun t => (block U T t,U i t)) = (P.map (block U T)).prod μ := by
  have h : IndepFun (block U T) (U i) P := by
    have d : Disjoint T {i} := Finset.disjoint_singleton_right.mpr hi
    exact (s.ind.indepFun_finset T {i} d s.meas).comp measurable_id
      (measurable_pi_apply (⟨i,by simp⟩ : ↥({i} : Finset ℕ)))
  rw [h.map_prod_eq_prod_map_map (measurableBlock s.meas T).aemeasurable
    (s.meas i).aemeasurable,(s.law i).map_eq]

/-- A fresh subject is evaluated against one fixed training sample. -/
structure Rule (μ : Measure Z) (i : ℕ) where
  train : Finset ℕ
  out : i ∉ train
  d : (↥train → Z) → Z → ℝ
  meas : Measurable (Function.uncurry d)
  lp : ∀ b, MemLp (d b) 2 μ

namespace Rule
variable (R : Rule μ i)

def eval (U : ℕ → Ω → Z) (t : Ω) := R.d (block U R.train t) (U i t)

def mean (b : ↥R.train → Z) := ∫ z, R.d b z ∂μ
def drift (U : ℕ → Ω → Z) := R.mean ∘ block U R.train
def noise (U : ℕ → Ω → Z) := R.eval U - R.drift U

theorem meanMeas : Measurable R.mean :=
  (R.meas.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem evalMeas (s : Sample P μ U) : Measurable (R.eval U) :=
  R.meas.comp ((measurableBlock s.meas _).prodMk (s.meas i))

omit [MeasurableSpace Ω] in
theorem noDrift (U : ℕ → Ω → Z) : Avoid U i (R.drift U) :=
  ⟨R.train,R.out,R.mean,R.meanMeas,rfl⟩

theorem shifted (b : ↥R.train → Z) : ∫ z, (R.d b z - R.mean b) ∂μ = 0 := by
  rw [integral_sub ((R.lp b).integrable (by norm_num)) (integrable_const _)]
  simp [mean]

omit [MeasurableSpace Ω] in
theorem noiseAvoid (U : ℕ → Ω → Z) (ne : j ≠ i) (h : j ∉ R.train) :
    Avoid U j (R.noise U) := by
  have sub : R.train ⊆ insert i R.train := Finset.subset_insert _ _
  let k : ↥(insert i R.train) := ⟨i,by simp⟩
  exact ⟨_,by simp [ne,h],_,(R.meas.comp ((restrictMeas sub).prodMk
    (measurable_pi_apply k))).sub (R.meanMeas.comp (restrictMeas sub)),rfl⟩

theorem orthogonal (s : Sample P μ U) {g : Ω → ℝ} (avoid : Avoid U i g)
    (ig : Integrable (fun t => R.noise U t * g t) P) :
    ∫ t, R.noise U t * g t ∂P = 0 := by
  obtain ⟨T,ht,f,mf,rfl⟩ := avoid
  let V := R.train ∪ T
  have a : R.train ⊆ V := Finset.subset_union_left
  have b : T ⊆ V := Finset.subset_union_right
  let w := fun t => (block U V t,U i t)
  let L := fun p : (↥V → Z) × Z =>
    (R.d (restrict a p.1) p.2 - R.mean (restrict a p.1))*f (restrict b p.1)
  have mw : Measurable w := (measurableBlock s.meas V).prodMk (s.meas i)
  have ml : Measurable L :=
    ((R.meas.comp (((restrictMeas a).comp measurable_fst).prodMk measurable_snd)).sub
      (R.meanMeas.comp ((restrictMeas a).comp measurable_fst))).mul
      (mf.comp ((restrictMeas b).comp measurable_fst))
  have law : P.map w = (P.map (block U V)).prod μ := blockLaw s (by simp [V,R.out,ht])
  have il : Integrable L (P.map w) :=
    (integrable_map_measure ml.aestronglyMeasurable mw.aemeasurable).mpr ig
  change ∫ t, L (w t) ∂P = 0
  rw [← integral_map mw.aemeasurable ml.aestronglyMeasurable,law]
  rw [law] at il
  rw [integral_prod L il]
  simp only [L,integral_mul_const,R.shifted,zero_mul,integral_zero]

end Rule

end
end CausalEconometrics.BLP.OOB
