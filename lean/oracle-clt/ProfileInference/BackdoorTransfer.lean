import ProfileInference.RowPercentile

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}
    {R : ℕ → ℕ → Ω → ℕ} {B : ℕ}

abbrev World (Ω : Type*) (B : ℕ) := Ω × (Fin B → Ω)

def rows (R : ℕ → ℕ → Ω → ℕ) (U : ℕ → Ω → S) (n : ℕ) (z : World Ω B)
    (i : Fin B) (j : ℕ) := U (R n j (z.2 i)) z.1

def boot (R : ℕ → ℕ → Ω → ℕ) (U : ℕ → Ω → S) (f : S → ℝ)
    (n : ℕ) (z : World Ω B) (i : Fin B) := avg (fun j => f (rows R U n z i j)) n

def unitProj : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

theorem scalar (h : Seeds P U) (r : Indices P R) {f : S → ℝ}
    (mf : Measurable f) (mom : MemLp (fun w => f (U 0 w)) 3 P) (B : ℕ) :
    BootstrapLaw (repeated P B) (gaussianReal 0 (Var[fun w => f (U 0 w); P]).toNNReal)
      root (∫ w, f (U 0 w) ∂P) (fun n z => avg (fun j => f (U j z.1)) n)
      (boot R U f) := by
  let v := fun s (_ : Unit) => f s
  have s : Study P U v := ⟨h,Measurable.of_eval (fun _ => mf),memLp_pi_iff.mpr fun _ => mom⟩
  have law := s.experiment r B unitProj.continuous.measurable unitProj.hasStrictFDerivAt
  have et : unitProj (target P U v) = ∫ w, f (U 0 w) ∂P :=
    (unitProj.integral_comp_comm (s.third.integrable (by norm_num))).symm
  have em (n : ℕ) (w : Ω) : unitProj (mean U v n w) = avg (fun j => f (U j w)) n := by
    simp [unitProj,mean,avg,v,div_eq_inv_mul]
  have eb : refits B R U v unitProj = boot R U f := by
    funext n z i
    simp [refits,unitProj,resample,boot,rows,avg,v,div_eq_inv_mul]
  simp only [et,em,eb] at law
  exact law

theorem negligibleProduct (h : Seeds P U) (r : Indices P R) {f : S → ℝ}
    (mf : Measurable f) (mom : MemLp (fun w => f (U 0 w)) 3 P)
    (i : Fin B) {Y : ℕ → World Ω B → ℝ} (my : ∀ n, Measurable (Y n))
    (small : TendstoInMeasure (repeated P B) Y atTop 0) :
    TendstoInMeasure (repeated P B) (fun n z => Y n z *
      (root n * (boot R U f n z i - ∫ w, f (U 0 w) ∂P))) atTop 0 := by
  let μ := reference B (gaussianReal 0 (Var[fun w => f (U 0 w); P]).toNNReal)
  let g : ℝ × (Fin B → ℝ) → ℝ := fun p => p.2 i - p.1
  have mg : Continuous g := by unfold g; fun_prop
  have law := scalar h r mf mom B
  unfold BootstrapLaw at law
  have m := law.continuous_comp mg
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff mg.measurable.aemeasurable).mpr inferInstance
  have t : TendstoInDistribution (fun n z => root n *
      (boot R U f n z i - ∫ w, f (U 0 w) ∂P)) atTop id (fun _ => repeated P B) (μ.map g) := by
    simp only [Function.comp_def,g,← mul_sub,sub_sub_sub_cancel_right] at m
    refine ⟨m.forall_aemeasurable,aemeasurable_id,?_⟩
    convert m.tendsto using 2
    apply congrArg nhds
    apply Subtype.ext
    exact Measure.map_id
  exact smallProduct t my small

/-- For percentile inference it suffices to control the refits. The
study statistic used for centering disappears from the interval. -/
theorem transfer {μ : Measure ℝ} [IsProbabilityMeasure μ] {θ : ℝ}
    {X : ℕ → Ω → ℝ} {A C : ℕ → Ω → Fin B → ℝ}
    (law : BootstrapLaw P μ root θ X A) (mx : ∀ n, Measurable (X n))
    (mc : ∀ n, Measurable (C n))
    (gap : ∀ i, TendstoInMeasure P (fun n z => root n * (C n z i - A n z i)) atTop 0) :
    BootstrapLaw P μ root θ X C := by
  let V := fun n z => (root n * (θ - X n z),fun i => root n * (C n z i - X n z))
  have mv (n) : Measurable (V n) := by
    refine (measurable_const.mul (measurable_const.sub (mx n))).prodMk (Measurable.of_eval ?_)
    intro i
    exact measurable_const.mul (((measurable_pi_apply i).comp (mc n)).sub (mx n))
  unfold BootstrapLaw at law ⊢
  refine tendstoInDistribution_of_tendstoInMeasure_sub V id law ?_ (fun n => (mv n).aemeasurable)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((mv n).aemeasurable.sub (law.forall_aemeasurable n)).aestronglyMeasurable)).mpr
  intro ns inc
  obtain ⟨s,hs,lim⟩ := ProfileInference.simultaneous P _ gap ns inc
  refine ⟨s,hs,?_⟩
  filter_upwards [lim] with z hz
  simp only [V,Pi.sub_apply,Prod.mk_sub_mk,sub_self]
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  simp only [Pi.sub_apply,← mul_sub,sub_sub_sub_cancel_right]
  exact hz i

theorem oracle500 (h : Seeds P U) (r : Indices P R) {f : S → ℝ}
    (mf : Measurable f) (mom : MemLp (fun w => f (U 0 w)) 3 P)
    (pos : Var[fun w => f (U 0 w); P].toNNReal ≠ 0)
    {C : ℕ → World Ω 500 → Fin 500 → ℝ} (mc : ∀ n, Measurable (C n))
    (gap : ∀ i, TendstoInMeasure (repeated P 500)
      (fun n z => root n * (C n z i - boot R U f n z i)) atTop 0) :
    Intervals500 (repeated P 500) (∫ w, f (U 0 w) ∂P) C
      (gaussianReal 0 (Var[fun w => f (U 0 w); P]).toNNReal) := by
  let X := fun n (z : World Ω 500) => avg (fun j => f (U j z.1)) n
  have mx (n) : Measurable (X n) :=
    (Finset.measurable_fun_sum (Finset.range n) fun j _ =>
      (mf.comp (h.meas j)).comp measurable_fst).div_const _
  have lo := transfer (scalar h r mf mom 500) mx mc gap
  have minus := scalar h r (f := -f) mf.neg mom.neg 500
  have ne : boot (B := 500) R U (-f) = -boot R U f := by
    funext n z i
    simp [boot,avg,Finset.sum_neg_distrib,neg_div]
  have nv : Var[fun w => (-f) (U 0 w); P] = Var[fun w => f (U 0 w); P] :=
    variance_neg (X := fun w => f (U 0 w))
  rw [ne,nv] at minus
  simp only [Pi.neg_apply,integral_neg,avg,Finset.sum_neg_distrib,neg_div] at minus
  have hi := transfer (C := -C) minus (fun n => (mx n).neg) (fun n => (mc n).neg)
  have := nullSingletonClass_gaussianReal (μ := 0) pos
  refine point500 lo (hi ?_) ?_ mc
  · intro i
    have g := gap i
    rw [tendstoInMeasure_iff_norm] at g ⊢
    intro ε ep
    apply (g ε ep).congr
    intro n
    simp only [Pi.neg_apply,neg_sub_neg,Pi.zero_apply,sub_zero,norm_mul,Real.norm_eq_abs,
      abs_sub_comm]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold root
    positivity

end
end CausalEconometrics.Backdoor
