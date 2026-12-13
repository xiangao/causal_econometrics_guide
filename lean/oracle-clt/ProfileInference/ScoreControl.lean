import ProfileInference.ScoreSystem

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}

def deviation (F : Score I J) (θ : Vec J) (μ : Vec I) (b : Vec J) (m : Vec I) :=
  F b m - F θ m - bread F θ μ (b-θ)

def relative (F : Score I J) (θ : Vec J) (μ : Vec I) (b : Vec J) (m : Vec I) :=
  ‖deviation F θ μ b m‖ / ‖b-θ‖

theorem relativeLimit (hf : ContDiff ℝ 1 F) (θ : Vec J) (μ : Vec I) :
    Tendsto (fun x : Vec J × Vec I => relative F θ μ x.1 x.2) (𝓝 (θ,μ)) (𝓝 0) := by
  have hs := systemSmooth hf
  have h := (hs.contDiffAt (x := (θ,μ))).hasStrictFDerivAt
    ((hs.differentiable one_ne_zero _).hasFDerivAt) one_ne_zero
  have p : Tendsto (fun x : Vec J × Vec I => (x,(θ,x.2))) (𝓝 (θ,μ))
      (𝓝 ((θ,μ),(θ,μ))) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
  apply (h.isLittleO.norm_norm.tendsto_div_nhds_zero.comp p).congr
  rintro ⟨b,m⟩
  simp [relative,deviation,system,bread,Prod.norm_def]
  rw [← map_sub,show (b,m) - (θ,m) = (b-θ,0) by ext <;> simp]

theorem deviationBound (F : Score I J) (θ b : Vec J) (μ m : Vec I) :
    ‖deviation F θ μ b m‖ = relative F θ μ b m * ‖b-θ‖ := by
  by_cases he : b = θ
  · simp [he,deviation]
  · exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))).symm

theorem parameterBound {H : Vec J →L[ℝ] Vec J} (hi : H.IsInvertible)
    {v s t : Vec J} {r : ℝ}
    (he : ‖s-t-H v‖ = r * ‖v‖) (hr : ‖H.inverse‖ * r < 1/2) :
    ‖v‖ ≤ (2*‖H.inverse‖)*(‖s‖+‖t‖) := by
  have hv : ‖v‖ ≤ ‖H.inverse‖ * ‖H v‖ := by
    simpa only [hi.inverse_apply_self] using H.inverse.le_opNorm (H v)
  have e : ‖H v‖ ≤ ‖s‖+‖t‖+r*‖v‖ := by
    have h := norm_sub_le (s-t) (s-t-H v)
    rw [sub_sub_cancel,he] at h
    exact h.trans (add_le_add_left (norm_sub_le _ _) _)
  have z := hv.trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right hr.le (norm_nonneg v)]

end
end CausalEconometrics.QMLInference
