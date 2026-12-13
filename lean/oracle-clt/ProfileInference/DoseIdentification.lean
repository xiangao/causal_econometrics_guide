import ProfileInference.DoseTrends

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}
variable {Γ : Type} [MeasurableSpace Γ] {N : Study Γ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
namespace Study

theorem sameDose (h : M.Regular μ) (k : N.Regular ν) (law : M.law μ = N.law ν) :
    μ = ν := by rw [← h.marginal,law,k.marginal]

theorem sameChange (h : M.Regular μ) (k : N.Regular μ) (law : M.law μ = N.law μ) :
    M.own =ᵐ[μ] N.own := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ h.ownInt k.ownInt
  intro s hs _
  rw [← h.group hs,law,k.group hs]

theorem sameDiagonal (h : M.Regular μ) (k : N.Regular μ)
    (s : Design μ) (p : M.parallel μ) (q : N.parallel μ) (law : M.law μ = N.law μ) :
    M.diagonal =ᵐ[μ] N.diagonal := by
  filter_upwards [h.ordinary s p,k.ordinary s q,sameChange h k law] with d a b e
  rw [a,b,e,law]

theorem samePopulation (h : M.Regular μ) (k : N.Regular μ) (s : Design μ)
    (p : M.parallel μ) (q : N.parallel μ) (sp : M.strong μ) (sq : N.strong μ)
    (law : M.law μ = N.law μ) : M.ate μ =ᵐ[μ.restrict pos] N.ate μ :=
  (h.strongID s p sp).trans (EventuallyEq.trans (ae_restrict_of_ae (sameDiagonal h k s p q law))
    (k.strongID s q sq).symm)

theorem Regular.diagInt (h : M.Regular μ) : Integrable M.diagonal μ :=
  h.ownInt.sub (h.pathInt 0)

theorem Regular.ateInt (h : M.Regular μ) (s : Design μ) (p : M.parallel μ) (sp : M.strong μ) :
    IntegrableOn (M.ate μ) pos μ :=
  h.diagInt.integrableOn.congr (h.strongID s p sp).symm

end Study

def gap (L : Measure Record) (S : Set ℝ) := localMean L S - control L

theorem Study.Regular.groupGain (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    {S : Set ℝ} (hs : MeasurableSet S) (hp : μ S ≠ 0) :
    gap (M.law μ) S = (∫ g in S, M.diagonal g ∂μ) / μ.real S := by
  rw [gap,h.average hs, integral_congr_ae (ae_restrict_of_ae (h.ordinary s p)),
    integral_sub h.ownInt.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,sub_div,mul_div_cancel_left₀ _ (realPos hp).ne']

theorem Study.Regular.groupATE (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    (sp : M.strong μ) {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ pos) (hp : μ S ≠ 0) :
    gap (M.law μ) S = (∫ g in S, M.ate μ g ∂μ) / μ.real S := by
  rw [h.groupGain s p hs hp,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset sub (h.strongID s p sp))]

theorem Study.Regular.atomicGain (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    {d : ℝ} (hd : μ {d} ≠ 0) : gap (M.law μ) {d} = M.diagonal d := by
  have e : EqOn M.diagonal (fun _ => M.diagonal d) {d} := by
    intro g hg; rw [mem_singleton_iff.mp hg]
  rw [h.groupGain s p (measurableSet_singleton _) hd,
    setIntegral_congr_fun (measurableSet_singleton _) e,setIntegral_const,smul_eq_mul,
    mul_div_cancel_left₀ _ (realPos hd).ne']

end
end CausalEconometrics.ContinuousDiD
