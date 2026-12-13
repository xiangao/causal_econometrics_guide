import ProfileInference.LocalTransfer

/-! A linearization at the reference law with the bounded gradient as
influence function suffices for regularity on every bounded score path. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}
open Influence

variable {T : (Z → ℝ) → ℝ} {D : ℕ → Ω → ℝ}

omit [MeasurableSpace Z] [MeasurableSpace Ω] in
theorem movingIdentity (U : ℕ → Ω → Z) (f : Z → ℝ) (D : ℕ → Ω → ℝ)
    (T : (Z → ℝ) → ℝ) (s : Z → ℝ) (h : ℝ) (n : ℕ) (ω : Ω) :
    moving D T s h n ω - (rootSum U f n ω - shift T s h n) =
      linearError U f D (T (fun _ => 1)) n ω := by
  unfold moving centered shift rootSum linearError scoreMean
  by_cases hn : n = 0
  · simp [hn]
  have pos : (0:ℝ) < n := by positivity
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

theorem centeredOracle (a : Sample P μ U) (hs : Score μ s) (grad : Gradient μ T f)
    (h u : ℝ) :
    Tendsto (fun n => ∫ ω, wave u (rootSum U f n ω - shift T s h n) ∂localLaw P U s h n)
      atTop (𝓝 (charFun (gaussianReal 0 (Var[f; μ]).toNNReal) u)) := by
  let c := h*(∫ z, s z*f z ∂μ)
  have sh : Tendsto (fun n => wave u (-shift T s h n)) atTop (𝓝 (wave u (-c))) :=
    (waveContinuous u).continuousAt.tendsto.comp (shiftLimit (grad.derivative s hs) h).neg
  have lim := (oracleShift a hs grad.toScore h u).mul sh
  have e : wave u c * wave u (-c) = 1 := by rw [← waveAdd]; simp [wave]
  rw [mul_assoc,e,mul_one] at lim
  apply lim.congr
  intro n
  simp_rw [sub_eq_add_neg,waveAdd,integral_mul_const]

theorem regularOfLinear (a : Sample P μ U) (grad : Gradient μ T f)
    (md : ∀ n, Measurable (D n))
    (err : TendstoInMeasure P (linearError U f D (T (fun _ => 1))) atTop 0) :
    Regular P μ U T D (gaussianReal 0 (Var[f; μ]).toNNReal) := by
  intro s hs
  refine ⟨md,fun h => ?_⟩
  have mx (n) : Measurable (moving D T s h n) :=
    measurable_const.mul ((md n).sub measurable_const)
  let Y := fun n ω => rootSum U f n ω - shift T s h n
  have my (n) : Measurable (Y n) :=
    (sumMeas a grad.toTest n).sub measurable_const
  have small : TendstoInMeasure P (fun n ω => moving D T s h n ω - Y n ω) atTop 0 := by
    simp only [Y,movingIdentity]
    exact err
  refine ⟨fun n => (mx n).aemeasurable, aemeasurable_id, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  change Tendsto (fun n => charFun ((localLaw P U s h n).map (moving D T s h n)) u)
    atTop (𝓝 (charFun ((gaussianReal 0 (Var[f; μ]).toNNReal).map id) u))
  rw [Measure.map_id]
  simp_rw [waveMap u (mx _)]
  have tr := localTransfer a hs h u mx my small
  have lim := centeredOracle a hs grad h u
  simpa only [Y,sub_add_cancel,zero_add] using tr.add lim

end
end CausalEconometrics.Efficiency
