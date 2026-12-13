import ProfileInference.ScoreControl
import ProfileInference.Delta

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}

def modulus (F : Score I J) (c : Vec J → ℝ) (θ : Vec J) (μ : Vec I)
    (b : Vec J) (m : Vec I) :=
  (Bootstrap.ratio c (fderiv ℝ c θ) b θ + ‖sensitivity F c θ μ‖ * relative F θ μ b m) *
    (2 * ‖(bread F θ μ).inverse‖)

theorem Regular.small (h : Regular F c θ μ) :
    Tendsto (fun x : Vec J × Vec I => modulus F c θ μ x.1 x.2)
      (𝓝 (θ,μ)) (𝓝 0) := by
  have p : Tendsto (fun x : Vec J × Vec I => (x.1,θ)) (𝓝 (θ,μ)) (𝓝 (θ,θ)) :=
    continuousAt_fst.prodMk_nhds tendsto_const_nhds
  have hd := h.target.contDiffAt.hasStrictFDerivAt
    ((h.target.differentiable one_ne_zero θ).hasFDerivAt) one_ne_zero
  have l := ((Bootstrap.ratioVanish hd).comp p).add
    ((relativeLimit h.smooth θ μ).const_mul ‖sensitivity F c θ μ‖)
  simpa only [mul_zero,add_zero,zero_mul] using!
    l.mul_const (2 * ‖(bread F θ μ).inverse‖)

theorem Regular.bound (h : Regular F c θ μ) :
    ∀ᶠ x : Vec J × Vec I in 𝓝 (θ,μ), ∀ a : ℝ, 0 ≤ a →
      ‖a*(c x.1-c θ) - a*influence F c θ μ x.2‖ ≤
        (modulus F c θ μ x.1 x.2 + ‖sensitivity F c θ μ‖)*(a*‖F x.1 x.2‖) +
        modulus F c θ μ x.1 x.2 * ‖a • F θ x.2‖ := by
  let A := sensitivity F c θ μ
  let H := bread F θ μ
  have l := (relativeLimit h.smooth θ μ).const_mul ‖H.inverse‖
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x hx
  intro a ha
  let b := x.1
  let m := x.2
  let r := Bootstrap.ratio c (fderiv ℝ c θ) b θ
  let z := relative F θ μ b m
  have pb := parameterBound h.rank (v := b-θ) (s := F b m) (t := F θ m)
    (deviationBound F θ b μ m) hx
  have hd : ‖c b-c θ-fderiv ℝ c θ (b-θ)‖ = r*‖b-θ‖ := by
    by_cases he : b = θ
    · simp [he]
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))).symm
  have eq : c b - c θ - influence F c θ μ m =
      c b-c θ-fderiv ℝ c θ (b-θ) - A (deviation F θ μ b m) + A (F b m) := by
    have id : A (bread F θ μ (b-θ)) = fderiv ℝ c θ (b-θ) :=
      congrArg (fderiv ℝ c θ) (h.rank.inverse_apply_self _)
    change c b - c θ - -A (F θ m) = _
    rw [deviation,map_sub A,map_sub A,id]
    ring
  have h0 : 0 ≤ r + ‖A‖ * z := by unfold r z Bootstrap.ratio relative; positivity
  have first : ‖c b - c θ - influence F c θ μ m‖ ≤
      (r + ‖A‖ * z)*‖b-θ‖ + ‖A‖*‖F b m‖ := by
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (A.le_opNorm _))
    refine (norm_sub_le _ _).trans ?_
    rw [hd,add_mul,mul_assoc]
    exact add_le_add_right ((A.le_opNorm _).trans_eq
      (congrArg (‖A‖ * ·) (deviationBound F θ b μ m))) _
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg ha,norm_smul,Real.norm_of_nonneg ha]
  apply (mul_le_mul_of_nonneg_left (first.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left pb h0) _)) ha).trans
  change _ ≤ ((r + ‖A‖ * z)*(2 * ‖H.inverse‖) + ‖A‖)*(a*‖F b m‖) +
    ((r + ‖A‖ * z)*(2 * ‖H.inverse‖)) * (a * ‖F θ m‖)
  dsimp only [A,H,r,z,b,m]
  exact le_of_eq (by ring)

end
end CausalEconometrics.QMLInference
