import ProfileInference.Logit

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {z : I → J → ℝ} {a p : I → ℝ}

def shifted (z : I → J → ℝ) (a : I → ℝ) (v : ((I → ℝ) × (J → ℝ)) × (J → ℝ)) :=
  score z a (v.1.1,v.2) - v.1.2

theorem shiftedSmooth (z : I → J → ℝ) (a : I → ℝ) : ContDiff ℝ 1 (shifted z a) :=
  ((scoreSmooth z a).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
    (contDiff_snd.comp contDiff_fst)

private theorem path (b : J → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E) :
      HasFDerivAt (fun d : J → ℝ => (r,d)) (ContinuousLinearMap.inr ℝ E (J → ℝ)) b :=
    (hasFDerivAt_const r b (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)

theorem shiftedPartial (z : I → J → ℝ) (a p : I → ℝ) (b : J → ℝ) :
    (fderiv ℝ (shifted z a) ((p,0),b)).comp
      (ContinuousLinearMap.inr ℝ ((I → ℝ) × (J → ℝ)) (J → ℝ)) = partialScore z a p b := by
  have left := ((shiftedSmooth z a).differentiable one_ne_zero ((p,0),b)).hasFDerivAt
  have right := ((scoreSmooth z a).differentiable one_ne_zero (p,b)).hasFDerivAt
  have l := left.comp (f := fun d => ((p,(0:J → ℝ)),d)) b (path b (p,(0:J → ℝ)))
  have r := right.comp (f := fun d => (p,d)) b (path b p)
  exact l.unique (by simpa only [partialScore,Function.comp_def,shifted,sub_zero] using r)

/-- Invert the score jointly in frequencies and residuals. The inverse
also recovers a solver's coefficients when they are not known in advance
to lie near the population root. -/
theorem Logistic.inverse (h : Logistic z a p) :
    ∃ B : (I → ℝ) × (J → ℝ) → J → ℝ, ContDiffAt ℝ 1 B (p,0) ∧
      ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), ∀ b, score z a (v.1,b) = v.2 → b = B v := by
  obtain ⟨d,hd⟩ := h.root
  have sm := (shiftedSmooth z a).contDiffAt (x := ((p,0),d))
  have inv := informationInvertible h.positive h.rank a d
  rw [← shiftedPartial] at inv
  refine ⟨sm.implicitFunction one_ne_zero inv,sm.contDiffAt_implicitFunction one_ne_zero inv,?_⟩
  have pos : ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), ∀ i, 0 < v.1 i :=
    eventually_all.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (h.positive i))
  filter_upwards [pos,sm.eventually_apply_implicitFunction one_ne_zero inv] with v hp eq
  intro b hb
  simp only [shifted,hd,sub_zero,sub_eq_zero] at eq
  exact scoreInjective hp h.rank (hb.trans eq.symm)

theorem Logistic.errorBound (h : Logistic z a p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)),
      ∀ b, score z a (v.1,b) = v.2 → ‖b-logit z a v.1‖ ≤ C * ‖v.2‖ := by
  obtain ⟨B,sm,inv⟩ := h.inverse
  obtain ⟨C,s,hs,lip⟩ := sm.exists_lipschitzOnWith
  have fst : Tendsto Prod.fst (𝓝 (p,(0 : J → ℝ))) (𝓝 p) := continuous_fst.continuousAt
  have zero := fst.prodMk_nhds (tendsto_const_nhds (x := (0:J → ℝ)))
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [hs,inv,zero.eventually hs,zero.eventually inv,fst.eventually h.localFit.2]
    with v hv h1 hv0 h2 h3
  intro b hb
  rw [h1 b hb,h2 _ h3]
  simpa [Prod.norm_def] using lip.norm_sub_le hv hv0

end
end CausalEconometrics.Regression
