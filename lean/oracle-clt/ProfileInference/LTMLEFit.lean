import ProfileInference.LTMLERegime

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open ATT Influence Gates
open LMTP (Fit Arm ProductRate)

/-- Targeted means in original outcome units. p and g are the two
cumulative denominators, after any bounds. -/
structure Input where
  p : ℝ
  g : ℝ
  b : ℝ
  q : ℝ

def fitted (a : Bool) (z : Record) (f : Input) : Fit :=
  let m := LMTP.regression f.b f.b f.q f.q (outcome z)
  ⟨weights a z.1 f.p f.g,m,m⟩

theorem residual (a : Bool) (z : Record) (f : Input) :
    (fitted a z f).targeting =
      (if z.1.2.1 = a then f.p⁻¹ * (f.q-f.b) else 0) +
      (if z.1.2 = (a,a) then f.g⁻¹ * (outcome z-f.q) else 0) := by
  simp [Fit.targeting,fitted,LMTP.correction,weights,LMTP.regression,ite_mul]

variable {Ω : Type*} (U : ℕ → Ω → Record)
abbrev Predictions (Ω : Type*) := ℕ → ℕ → Ω → Input

def arm (a : Bool) (f : Predictions Ω) : Arm Record Ω :=
  ⟨policy a,fun n i t => fitted a (U i t) (f n i t)⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Same-sample conditions. The small terms require both root-n
cancellation of their average and vanishing empirical mean square. -/
structure Rates (P : Measure Ω) (a : Bool) (f : Predictions Ω) : Prop where
  pred : ∀ n i, Measurable ((arm U a f).prediction n i)
  val : ∀ n i, Measurable ((arm U a f).validation n i)
  mt : ∀ n i, Measurable ((arm U a f).targeting n i)
  balance : Small P ((arm U a f).delta U Fit.balance)
  noise : Small P ((arm U a f).delta U Fit.noise)
  first : ProductRate P ((arm U a f).delta U Fit.dw) ((arm U a f).delta U Fit.dx)
  path : ProductRate P ((arm U a f).delta U Fit.dp) ((arm U a f).delta U Fit.dy)
  solved : TendstoInMeasure P (scale (arm U a f).targeting) atTop 0

variable {U}

theorem accuracy {a : Bool} {f : Predictions Ω} (h : Rates U P a f) :
    (arm U a f).Accurate P U := by
  have zero : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have tr : (fun n i t => ((arm U a f).fit n i t).transfer) = fun _ _ _ => 0 := by
    funext n i t
    exact sub_self _
  have gp : (arm U a f).gap = fun _ _ _ => 0 := by
    funext n i t
    exact sub_self _
  refine ⟨h.pred,h.val,h.mt,?_,h.balance,h.noise,h.first,h.path,h.solved,?_⟩
  · rw [tr]
    refine ⟨fun _ _ => measurable_const,?_,?_⟩
    · unfold scale; simpa [avg,scoreMean] using zero
    unfold square; simpa [scoreMean] using zero
  rw [gp]
  unfold LMTP.MSE square; simpa [scoreMean] using zero

end
end CausalEconometrics.LTMLE
