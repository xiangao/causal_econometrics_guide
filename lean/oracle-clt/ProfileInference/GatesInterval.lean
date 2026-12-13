import ProfileInference.GatesRatio

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

def Inference (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Z) (D : Z → ℝ)
    (est : ℕ → Ω → ℝ) (R : ℕ → ℕ → Ω → ℝ) (θ : ℝ) :=
  let v := Var[D; μ]
  TendstoInMeasure P (fun n t => scoreSpread n (fun i => R n i t)) atTop (fun _ => v) ∧
  TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (est n t - θ))
    atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) ∧
  (0 < v → ∀ z : ℝ, 0 ≤ z →
    WaldLimits P est (fun n t => scoreSE n (fun i => R n i t)) θ (Real.sqrt v) z)

omit [IsProbabilityMeasure μ] in
theorem inference {D : Z → ℝ} {est : ℕ → Ω → ℝ} {θ : ℝ}
    (s : Sample P μ U) (h : Expansion P μ U D est F θ) :
    Inference P μ D est F θ := by
  obtain ⟨var,clt⟩ := h.limit s
  refine ⟨var,clt,?_⟩
  intro pos z hz
  exact h.wald s ⟨Real.sqrt (Var[D; μ]),Real.sqrt_nonneg _⟩ (Real.sqrt_pos.mpr pos)
    (Real.sq_sqrt pos.le).symm z hz

open Selection
variable {S τ : Z → ℝ} {A B C D : Tail μ S τ} {L : Selection P A} {H : Selection P B}
  {M : Selection P C} {N : Selection P D}

/-- Each bin is a difference of cumulative groups. Dividing by the realized
share accounts for rounding or ties subject to the calibration condition. -/
theorem gates (s : Sample P μ U) (pos : A.p < B.p) (l : L.Accuracy U F) (h : H.Accuracy U F) :
    Inference P μ (score A B) (reported L H F) (rows L H F) (effect A B) :=
  inference s (reportedExpansion s pos l h)

/-- Use one subject sequence for both bins. The variance of the
difference retains the covariance due to both estimated boundaries. -/
theorem pairedGates (s : Sample P μ U) (ab : A.p < B.p) (cd : C.p < D.p)
    (l : L.Accuracy U F) (h : H.Accuracy U F) (m : M.Accuracy U F) (n : N.Accuracy U F) :
    TendstoInMeasure P (fun k t => scoreCov k (fun i => rows M N F k i t)
      (fun i => rows L H F k i t)) atTop (fun _ => cov[score C D,score A B; μ]) ∧
    Inference P μ (fun z => score C D z - score A B z)
      (fun k t => reported M N F k t - reported L H F k t)
      (fun k i t => rows M N F k i t - rows L H F k i t)
      (effect C D - effect A B) := by
  have x := reportedExpansion s cd m n
  have y := reportedExpansion s ab l h
  exact ⟨x.covLimit s y,inference s (x.difference s y)⟩

end
end CausalEconometrics.Gates
