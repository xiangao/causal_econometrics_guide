import ProfileInference.JointLimit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}

def demean (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (t : Ω) := F n i t - avg F n t

omit [MeasurableSpace Ω] in
/-- The all-ones denominator reduces the ratio expansion to an ordinary
mean. This also handles mathlib's zero-divisor convention at n = 0. -/
theorem unitEstimate (F : ℕ → ℕ → Ω → ℝ) :
    estimate (fun _ _ => 1) F = avg F := by
  funext n t
  by_cases hn : n = 0
  · simp [hn,estimate,avg,scoreMean]
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [estimate,share,scoreMean,avg,hp]

variable {X : Z → ℝ} {F : ℕ → ℕ → Ω → ℝ} {θ : ℝ}

theorem meanExpansion (s : Sample P μ U) (mx : Measurable X) (moment : MemLp X 2 μ)
    (center : ∫ z, X z ∂μ = θ) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P (fun i => X ∘ U i) F)
    (mse : smallSquare P (fun i => X ∘ U i) F) :
    Expansion P μ U (fun z => X z - θ) (avg F) (demean F) θ := by
  let Y := fun z => X z - θ
  have my : Measurable Y := mx.sub measurable_const
  have mom : MemLp Y 2 μ := moment.sub (memLp_const θ)
  have zero : ∫ z, Y z ∂μ = 0 := by
    dsimp [Y]
    rw [integral_sub (moment.integrable (by norm_num)) (integrable_const _),center]
    simp
  have ma (n) : Measurable (avg F n) := by unfold avg scoreMean; fun_prop
  refine ⟨my,ma,fun n i => (mf n i).sub (ma n),mom,zero,?_,?_⟩
  · refine TendstoInMeasure.congr (fun n => Eventually.of_forall fun t => ?_) (by rfl) rate
    by_cases hn : n = 0
    · simp [linearError,hn]
    have hp : (0:ℝ) < n := by positivity
    simp only [linearError,avg,scoreMean,Function.comp_apply,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
    ring
  · have law := ((s.law 0).identDistrib HasLaw.id).comp my
    have h : Study P (fun _ _ => 1) (fun i => X ∘ U i) θ 1 := by
      refine ⟨fun _ => measurable_const,fun i => mx.comp (s.meas i),fun _ _ => Or.inr rfl,
        ?_,?_,by simp,one_pos,?_,?_,?_,?_⟩
      · intro i j ne
        exact (s.ind.indepFun ne).comp (measurable_const (a := (1:ℝ)))
          (measurable_const (a := (1:ℝ)))
      · exact fun _ => IdentDistrib.refl aemeasurable_const
      · unfold centered; simpa only [one_mul,Function.comp_def,Y] using law.memLp_iff.mpr mom
      · unfold centered; simpa only [one_mul,Function.comp_def,Y] using
          s.ind.comp (fun _ => Y) (fun _ => my)
      · intro i
        unfold centered; simpa only [one_mul,Function.comp_def,Y] using
          ((s.law i).identDistrib (s.law 0)).comp my
      · simpa only [centered,one_mul,Function.comp_def,Y] using law.integral_eq.trans zero
    simpa only [smallSquare,centered,residual,unitEstimate,demean,one_mul,Function.comp_def] using
      h.residualLimit mf rate mse

end
end CausalEconometrics.ATT
