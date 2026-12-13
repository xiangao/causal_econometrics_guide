import ProfileInference.BinaryIVIdentification

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Bool} {V : Ω → ℝ}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem armIntegral (z : Bool) (pos : 0 < P.real {ω | Z ω = z}) (v : Ω → ℝ) :
    (∫ ω in {w | Z w = z}, v ω ∂P) = P.real {w | Z w = z} * arm P Z z v := by
  rw [arm,mul_div_cancel₀ _ pos.ne']

omit [IsProbabilityMeasure P] in
theorem total (mz : Measurable Z) (hi : Integrable V P) :
    (∫ ω, V ω ∂P) =
      (∫ ω in {w | Z w = true}, V ω ∂P) + ∫ ω in {w | Z w = false}, V ω ∂P := by
  have e : {w | Z w = true}ᶜ = {w | Z w = false} := by
    ext ω
    cases h : Z ω <;> simp [h]
  rw [← integral_add_compl (onArm mz true) hi,e]

theorem mass (mz : Measurable Z) :
    P.real {w | Z w = true} + P.real {w | Z w = false} = 1 := by
  simpa using (total mz (integrable_const (μ := P) (1:ℝ))).symm

omit [IsProbabilityMeasure P] in
omit [MeasurableSpace Ω] in
theorem bitIndicator (Z : Ω → Bool) :
    bit ∘ Z = {ω | Z ω = true}.indicator (1 : Ω → ℝ) := by
  funext ω
  simp [bit,Set.indicator]

theorem bitL2 (mz : Measurable Z) : MemLp (bit ∘ Z) 2 P := by
  rw [bitIndicator]
  exact (memLp_const (1:ℝ)).indicator (onArm mz true).nullMeasurableSet

theorem slopeCov (mz : Measurable Z) (pos : ∀ z, 0 < P.real {ω | Z ω = z})
    (hv : MemLp V 2 P) :
    cov[V,bit ∘ Z; P] =
      P.real {w | Z w = true} * P.real {w | Z w = false} * contrast P Z V := by
  have e : V * (bit ∘ Z) = {w | Z w = true}.indicator V := by
    funext ω
    cases h : Z ω <;> simp [Set.indicator,bit,h]
  rw [covariance_eq_sub hv (bitL2 mz),e,integral_indicator (onArm mz true),
    bitIndicator,integral_indicator_one (onArm mz true),total mz (hv.integrable (by norm_num)),
    armIntegral true (pos true),armIntegral false (pos false),contrast]
  linear_combination -P.real {w | Z w = true} * arm P Z true V * mass (P := P) mz

namespace Trial
variable (D : Trial Ω)

omit [IsProbabilityMeasure P] in
theorem outcomeL2 (h : D.Randomized P) (hy : ∀ d, MemLp (D.Y d) 2 P) :
    MemLp D.outcome 2 P := by
  unfold outcome
  rw [selectEq]
  exact MemLp.piecewise (onArm (D.muptake h) true).nullMeasurableSet
    ((hy true).restrict _) ((hy false).restrict _)

omit [IsProbabilityMeasure P] in
theorem armEvent (h : D.Randomized P) (z t : Bool) :
    arm P D.Z z (fun ω => if D.uptake ω = t then 1 else 0) =
      P.real ({ω | D.Z ω = z} ∩ {ω | D.uptake ω = t}) / P.real {ω | D.Z ω = z} := by
  have e : (fun ω => if D.uptake ω = t then (1:ℝ) else 0) =
      {ω | D.uptake ω = t}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp [Set.indicator]
  rw [arm,e,setIntegral_indicator (onArm (D.muptake h) t)]
  simp

theorem complementStage (h : D.Randomized P) :
    1 - arm P D.Z true (fun ω => if D.uptake ω = false then 1 else 0)
      - arm P D.Z false D.received = contrast P D.Z D.received := by
  have e : (fun ω => if D.uptake ω = false then (1:ℝ) else 0) =
      fun ω => 1 - D.received ω := by
    funext ω
    cases ht : D.uptake ω <;> simp [received,bit,ht]
  have i : Integrable D.received P := (bitL2 (D.muptake h)).integrable (by norm_num)
  rw [e,contrast,arm,integral_sub (integrable_const _) i.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,sub_div,div_self (h.overlap true).ne']
  unfold arm
  ring

theorem waldCov (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (hy : ∀ d, MemLp (D.Y d) 2 P) (pos : 0 < P.real D.C) :
    0 < cov[D.received, bit ∘ D.Z; P] ∧
    cov[D.outcome, bit ∘ D.Z; P] / cov[D.received, bit ∘ D.Z; P] = D.late P := by
  have w := D.wald h hm (fun d => (hy d).integrable (by norm_num)) pos
  have r : MemLp D.received 2 P := bitL2 (D.muptake h)
  have a := mul_pos (h.overlap true) (h.overlap false)
  rw [slopeCov h.mz h.overlap r,slopeCov h.mz h.overlap (D.outcomeL2 h hy),
    mul_div_mul_left _ _ a.ne']
  exact ⟨mul_pos a w.1,w.2⟩

end Trial

end
end CausalEconometrics.BinaryIV
