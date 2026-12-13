import ProfileInference.EntropyPerturbation

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy
open Regression
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p : I → ℝ}

/-- Change frequencies in the scale direction and add any requested
residual direction. Both contributions to the derivative vanish. -/
theorem Model.scaleDirection (h : Model x a p) (y : I → ℝ) (d : J → ℝ) :
    fderiv ℝ (adjusted x a y) (p,0) (p,d) = 0 := by
  let R := fun q => ((share a q - share a p) / share a p) • d
  let B := fun q => shiftedTilt x a (q,R q)
  have zero : R p = 0 := by simp [R]
  have sr : ContDiffAt ℝ 1 R p := by
    unfold R share treatedMass
    fun_prop (disch := exact h.mass.ne')
  have sm : ContDiffAt ℝ 1 B p := by
    have sb : ContDiffAt ℝ 1 (shiftedTilt x a) (p,R p) := by
      rw [zero]
      exact h.perturb.1.of_le (by decide)
    exact sb.comp (f := fun q => (q,R q)) p (contDiffAt_id.prodMk sr)
  have same : B p = tilt x a p := by simp only [B,zero,tiltZero]
  have path : HasDerivAt (fun t => share a (line p p t)) (share a p) 0 :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (lineDeriv p p) i).mul_const _
  have rd : HasDerivAt (fun t => R (line p p t)) d 0 := by
    have der := ((path.sub_const (share a p)).div_const (share a p)).smul_const d
    rw [div_self h.mass.ne',one_smul] at der
    exact der
  have deriv := ((h.smoothAdjusted y).differentiableAt (by decide)).hasFDerivAt
  have along := deriv.comp_hasDerivAt_of_eq 0 ((lineDeriv p p).prodMk rd) (by simp [atZero,zero])
  have eq : adjusted x a y ∘ (fun t => (line p p t,R (line p p t))) =
      (fun t => average x a y B id (line p p t)) := by
    funext t
    simp only [Function.comp_apply,adjusted,atTilt,average,gap,m,IPWRA.prediction,
      IPWRA.fit,controlWeight,B]
  rw [eq] at along
  have diff := h.averageChange y p sm same (Q := id) rfl (lineDeriv _ _)
  rw [(h.center y).1,(h.center y).2,add_zero,zero_div] at diff
  exact along.unique diff

theorem Model.orthogonalBalance (h : Model x a p) (y : I → ℝ) (d : J → ℝ) :
    fderiv ℝ (adjusted x a y) (p,0) (0,d) = 0 := by
  rw [show ((0,d) : Offset I J) = (p,d)-(p,0) by simp, map_sub,
    h.scaleDirection,h.scaleDirection,sub_zero]

/-- The derivative is locally Lipschitz. Use the segment between the
unperturbed and perturbed points to keep both frequencies identical. -/
theorem quadraticRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {u : E} (sm : ContDiffAt ℝ 2 f u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (u,u),
      ‖f v.2 - f v.1 - fderiv ℝ f v.1 (v.2 - v.1)‖ ≤ C * ‖v.2 - v.1‖^2 := by
  obtain ⟨C,s,hs,lip⟩ := (sm.fderiv_right (m := 1) (by decide)).exists_lipschitzOnWith
  have near : ∀ᶠ t in 𝓝 u, t ∈ s ∧ DifferentiableAt ℝ f t := by
    filter_upwards [hs,sm.eventually (by simp)] with t ht df
    exact ⟨ht,df.differentiableAt (by decide)⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  have ball := Metric.ball_mem_nhds u hr
  refine ⟨C,C.coe_nonneg,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod ball ball] with v hvw
  obtain ⟨hv,hw⟩ := hvw
  have inside := (convex_ball u r).segment_subset hv hw
  rw [sq,← mul_assoc]
  apply (convex_segment v.1 v.2).norm_image_sub_le_of_norm_fderiv_le'
    (fun t ht => (sub (inside ht)).2) _ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  intro t ht
  have close : t ∈ Metric.closedBall v.1 ‖v.2 - v.1‖ :=
    (convex_closedBall v.1 ‖v.2 - v.1‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall,dist_eq_norm]) ht
  rw [Metric.mem_closedBall,dist_eq_norm] at close
  exact (lip.norm_sub_le (sub (inside ht)).1 (sub hv).1).trans
    (mul_le_mul_of_nonneg_left close C.coe_nonneg)

theorem Model.balanceBound (h : Model x a p) (y : I → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), ∀ b, moments x a (v.1,b) = v.2 →
      ‖atTilt x a y v.1 b - effect x a y v.1‖ ≤ C * ‖v.2‖^2 := by
  obtain ⟨C,nn,bound⟩ := quadraticRemainder (h.smoothAdjusted y)
  have fst : Tendsto Prod.fst (𝓝 (p,(0 : J → ℝ))) (𝓝 p) := continuous_fst.continuousAt
  have zero := fst.prodMk_nhds (tendsto_const_nhds (x := (0:J → ℝ)))
  refine ⟨C,nn,?_⟩
  filter_upwards [h.perturb.2,fst.eventually h.near,
    (zero.prodMk_nhds tendsto_id).eventually bound] with v hb hq hv
  intro b he
  have diff : v - (v.1,0) = (0,v.2) := by ext <;> simp
  change ‖adjusted x a y v - adjusted x a y (v.1,0) -
    fderiv ℝ (adjusted x a y) (v.1,0) (v-(v.1,0))‖ ≤ C * ‖v-(v.1,0)‖^2 at hv
  rw [diff,hq.orthogonalBalance,sub_zero,adjustedZero,adjusted,hb b he] at hv
  simpa [Prod.norm_def] using hv

def weightedMean (u y : I → ℝ) := (∑ i, u i * y i) / ∑ i, u i

/-- The chapter's Hájek estimate normalizes the control mass separately.
Its discrepancy from the adjusted estimate is linear in the remaining
normalized covariate differences at the fitted control coefficients. -/
theorem hajekGap (h : Model x a p) (y : I → ℝ) (b : J → ℝ)
    (rank : (IPWRA.gram x (controlMass x a p b)).IsInvertible) :
    let u := controlMass x a p b
    let t := treatedMass a p
    let β := IPWRA.fit (divisor x (fun _ => b)) x (1-a) y p
    atTilt x a y p b - (weightedMean t y - weightedMean u y) =
      ∑ j, β j * (columns x u j / (∑ i, u i) - columns x t j / (∑ i, t i)) := by
  intro u t β
  let B := fun _ : I → ℝ => b
  have arm : Arm x (1-a) p B :=
    ⟨contDiffAt_const,h.intercept,by rw [controlWeight]; exact rank⟩
  have ht := (h.treated.center y).self_of_nhds
  have hc := (arm.center y).self_of_nhds
  simp only [row,zeroWeight,← mul_assoc,mul_sub,
    Finset.sum_sub_distrib,sub_eq_zero] at ht hc
  simp only [w,Pi.sub_apply,Pi.one_apply,← mul_assoc] at hc
  have tEq : ∑ i, t i * y i = ∑ i, t i * m x a y 0 p i := by
    exact ht
  have cEq : ∑ i, u i * y i = ∑ i, u i * ProfileInference.predictor x β i := hc
  have value : atTilt x a y p b =
      ((∑ i, t i * y i) - ∑ i, t i * ProfileInference.predictor x β i) / ∑ i, t i := by
    rw [atTilt,average,id_eq,tEq]
    simp only [gap,mul_sub,Finset.sum_sub_distrib]
    rfl
  rw [value,weightedMean,weightedMean,cEq]
  simp only [mul_sub,Finset.sum_sub_distrib,← mul_div_assoc,← Finset.sum_div,
    ← IPWRA.pairing,sub_div]
  ring

end
end CausalEconometrics.Entropy
