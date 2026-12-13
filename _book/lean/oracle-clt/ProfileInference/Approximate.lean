import ProfileInference.SolverGap
import ProfileInference.ScoreResidual

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {E : I → (J → ℝ) → ℝ} {x : I → K → ℝ} {a p y : I → ℝ} {L : ℝ}
    {f : (I → ℝ) → J → ℝ}

/-- The reference coefficients minimize the quantile objective locally,
including when the supplied logistic coefficients have a small error. -/
def Benchmark (E : I → (J → ℝ) → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (L : ℝ) (p : I → ℝ) (d : J → ℝ) :=
  ∃ b, ∀ᶠ v in 𝓝 (p,d), Best x y L (mass E a v) b

theorem Stable.benchmark (h : Stable (fun i r => E i (f r)) x a y L p)
    (law : ArmLaw (fun i r => E i (f r)) a p)
    (sm : ∀ i, ContDiffAt ℝ 1 (E i) (f p)) :
    Benchmark E x a y L p (f p) := by
  rcases h with eq|⟨b,g,R,cert⟩
  · exact ⟨0,Eventually.of_forall fun _ => Or.inl eq⟩
  have ct : ContinuousAt (mass E a) (p,f p) := by
    apply continuousAt_pi.mpr
    intro i
    have e := (sm i).continuousAt.comp (f := Prod.snd) (continuous_snd.continuousAt (x := (p,f p)))
    exact (((continuous_apply i).comp continuous_fst).continuousAt.mul continuousAt_const).mul
      ((continuousAt_const.sub e).div e (law.interior i).1.ne')
  have nn : ∀ᶠ v in 𝓝 (p,f p), ∀ i, 0 ≤ mass E a v i := by
    apply eventually_all.mpr
    intro i
    rcases law.binary i with hi|hi
    · simp [mass,hi]
    have pos : 0 < mass E a (p,f p) i := by
      simp only [mass,hi,mul_one,odds]
      exact mul_pos (law.positive i) (div_pos (sub_pos.mpr (law.interior i).2) (law.interior i).1)
    exact (((continuousAt_pi.mp ct i).eventually (lt_mem_nhds pos))).mono fun _ hv => le_of_lt hv
  refine ⟨b,?_⟩
  filter_upwards [nn,ct.eventually cert.optimal] with v hv ho
  exact Or.inr (ho hv)

omit [Fintype J] in
theorem Best.exact {b : K → ℝ} (hL : 1 ≤ L) (pos : ∀ i, 0 < E i (f p))
    (opt : Best x y L (mass E a (p,f p)) b) :
    computed E x a y L b (p,f p) = armValue (fun i r => E i (f r)) x a y L p := by
  rcases opt with eq|best
  · rw [computedEq hL pos,armValue,eq]
    simp only [div_one,sub_self,zero_mul,add_zero]
    rfl
  rw [computedEq hL pos,armValue,minimum]
  change ∀ c, objective x y (level L) (weights (fun i r => E i (f r)) a p) b ≤ objective x y (level L) (weights (fun i r => E i (f r)) a p) c at best
  rw [attained best]
  rfl

theorem armRate {q : ℕ → I → ℝ} {β : ℕ → J → ℝ} {c : ℕ → K → ℝ} {s ε : ℕ → ℝ}
    (law : ArmLaw (fun i r => E i (f r)) a p)
    (sm : ∀ i, ContDiffAt ℝ 1 (E i) (f p)) (hL : 1 ≤ L)
    (bench : Benchmark E x a y L p (f p))
    (lim : Tendsto q atTop (𝓝 p)) (fit : Tendsto (fun n => f (q n)) atTop (𝓝 (f p)))
    (est : Tendsto β atTop (𝓝 (f p))) (nn : ∀ n, 0 ≤ s n)
    (small : Tendsto (fun n => s n * ε n) atTop (𝓝 0))
    (rate : Tendsto (fun n => s n * ‖β n - f (q n)‖) atTop (𝓝 0))
    (ok : ∀ᶠ n in atTop, Checked x y L (mass E a (q n,β n)) (c n) (ε n)) :
    Tendsto (fun n => s n * (computed E x a y L (c n) (q n,β n) -
      armValue (fun i r => E i (f r)) x a y L (q n))) atTop (𝓝 0) := by
  obtain ⟨b,best⟩ := bench
  have e (i : I) : ContDiffAt ℝ 1 (fun v : (I → ℝ) × (J → ℝ) => E i v.2) (p,f p) :=
    (sm i).comp (f := Prod.snd) (p,f p) contDiffAt_snd
  have m (i : I) : ContDiffAt ℝ 1 (fun v : (I → ℝ) × (J → ℝ) => v.1 i * a i) (p,f p) :=
    ((contDiffAt_apply ℝ (fun _ : I => ℝ) i p (n := 1)).comp (f := Prod.fst) (p,f p) contDiffAt_fst).mul contDiffAt_const
  have dn : ContDiffAt ℝ 1 (normalizer E a) (p,f p) :=
    ContDiffAt.sum fun i _ => (m i).fun_div (e i) (law.interior i).1.ne'
  have pos : ∀ᶠ v in 𝓝 (p,f p), ∀ i, 0 < E i v.2 :=
    eventually_all.mpr fun i => (e i).continuousAt.eventually (lt_mem_nhds (law.interior i).1)
  have full : ContDiffAt ℝ 1 (computed E x a y L b) (p,f p) := by
    have baseSm : ContDiffAt ℝ 1
        (fun v : (I → ℝ) × (J → ℝ) => ∑ i, v.1 i * a i * (y i / E i v.2)) (p,f p) :=
      ContDiffAt.sum fun i _ => (m i).mul (contDiffAt_const.fun_div (e i) (law.interior i).1.ne')
    have obj : ContDiffAt ℝ 1 (fun v => objective x y (level L) (mass E a v) b) (p,f p) :=
      ContDiffAt.sum fun i _ => ((m i).mul
        ((contDiffAt_const.sub (e i)).fun_div (e i) (law.interior i).1.ne')).mul contDiffAt_const
    apply ((baseSm.add ((contDiffAt_const (c := L-1/L)).mul obj)).fun_div dn
      law.denomPos.ne').congr_of_eventuallyEq
    exact pos.mono fun _ hv => computedEq hL hv
  obtain ⟨C,S,hs,lip⟩ := full.exists_lipschitzOnWith
  have u := lim.prodMk_nhds est
  have v := lim.prodMk_nhds fit
  have dt := dn.continuousAt.tendsto.comp u
  have factor := ((tendsto_const_nhds (x := L-1/L)).div dt law.denomPos.ne').abs.mul_const
    (1 + ∑ j, |b j|)
  have upper := (factor.mul small).add (rate.const_mul (C:ℝ))
  simp only [mul_zero,add_zero] at upper
  apply squeeze_zero_norm' _ upper
  filter_upwards [u.eventually hs,v.eventually hs,u.eventually pos,v.eventually pos,
    u.eventually best,v.eventually best,ok] with n hu hv pu pv bu bv pass
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn n),← Best.exact hL pv bv]
  have first := Checked.bound hL pu pass bu
  have second := lip.norm_sub_le hu hv
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs] at second
  have bound := mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add first second)) (nn n)
  apply bound.trans_eq
  simp only [Pi.div_apply,Function.comp_apply]
  ring

end
end CausalEconometrics.Regression
