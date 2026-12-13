import ProfileInference.QuantileWeights

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ProfileInference.Quantile
open Influence
noncomputable section
variable {Ω S I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [DecidableEq I] [Fintype I] [Fintype J] [Fintype K]

def LogisticFit (P : Measure Ω) (obs : ℕ → Ω → S) (x : S → I) (a : S → ℝ)
    (z : I → J → ℝ) (β : ℕ → Ω → J → ℝ) :=
  ∀ j, TendstoInMeasure P (fun n ω =>
    logitScore (fun i => x (obs i ω)) (fun i => a (obs i ω)) n z (β n ω) j) atTop 0

def estimate (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → K → ℝ) (L : ℝ)
    (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → K → ℝ) (n : ℕ) (ω : Ω) :=
  upper n (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
    (prob z (β n ω)) (predictor w (γ n ω)) L

/-- The returned quantile coefficient may be any near-minimizer.
Comparison with the single benchmark c suffices. The tolerance is for
the loss divided by the full sample size. -/
structure Fit (P : Measure Ω) (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → K → ℝ) (L : ℝ) (c : K → ℝ)
    (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → K → ℝ) : Prop where
  meas : ∀ n, AEMeasurable (estimate obs x a y z w L β γ n) P
  near : ∃ δ : ℕ → Ω → ℝ, TendstoInMeasure P δ atTop 0 ∧
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      let empirical := risk n (fun i => x (obs i ω)) (fun i => a (obs i ω))
        (fun i => y (obs i ω)) (prob z (β n ω)) (level L)
      empirical (predictor w (γ n ω)) ≤ empirical (predictor w c) + δ n ω

variable {P : Measure Ω} [IsProbabilityMeasure P] {obs : ℕ → Ω → S}
    {x : S → I} {a y g : S → ℝ} {L : ℝ} {z : I → J → ℝ} {w : I → K → ℝ}
    {b : J → ℝ} {c : K → ℝ} {β : ℕ → Ω → J → ℝ} {γ : ℕ → Ω → K → ℝ}

omit [MeasurableSpace S] [DecidableEq I] [Fintype I] [IsProbabilityMeasure P] in
theorem LogisticFit.control (h : LogisticFit P obs x a z β) :
    LogisticFit P obs x (fun r => 1-a r) z (fun n ω => -β n ω) := by
  intro j
  rw [tendstoInMeasure_iff_dist]
  intro ε pos
  have eq (n : ℕ) (ω : Ω) :
      logitScore (fun i => x (obs i ω)) (fun i => 1-a (obs i ω)) n z (-β n ω) j =
      -logitScore (fun i => x (obs i ω)) (fun i => a (obs i ω)) n z (β n ω) j := by
    simp only [logitScore,scoreMean,complementProb,← neg_div,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [eq,Real.dist_eq,Pi.zero_apply,sub_zero,abs_neg] using
    tendstoInMeasure_iff_dist.mp (h j) ε pos

/-- Chapter 5, qb_upper. Both regressions use the full sample. Only
consistency of the normalized logit equations and a vanishing excess
loss are required of the fits. -/
theorem upperConsistent (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (law : Design P (obs 0) x a y (prob z b)) (hL : 1 ≤ L)
    (cert : Certificate P (obs 0) x a y (prob z b) (level L) w c g)
    (logit : LogisticFit P obs x a z β) (fit : Fit P obs x a y z w L c β γ) :
    TendstoInMeasure P (estimate obs x a y z w L β γ) atTop
      (fun _ => target P (obs 0) x a y (prob z b) (predictor w c) L) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (fit.meas n).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨δ,small,near⟩ := fit.near
  obtain ⟨r,hr,eq⟩ := simultaneous P _ logit ns hns
  obtain ⟨t,ht,lim⟩ := (small.comp (hns.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  have freq := law.frequencies indep ident cert.measurable cert.slope
  refine ⟨r ∘ t,hr.comp ht,?_⟩
  filter_upwards [eq,lim,near,freq] with ω h1 h2 h3 h4
  let k := ns ∘ r ∘ t
  have inc : StrictMono k := hns.comp (hr.comp ht)
  exact Frequencies.endpoint (ident 0).aemeasurable_fst z b w c law L hL cert h4 k inc
    (fun i => β (k i) ω) (fun i => γ (k i) ω) (fun j => (h1 j).comp ht.tendsto_atTop)
    (fun i => δ (k i) ω) h2 (inc.tendsto_atTop.eventually h3)

omit [MeasurableSpace S] [DecidableEq I] [Fintype I] in
theorem pairLimit {U V : ℕ → Ω → ℝ} {u v : ℝ}
    (mu : ∀ n, AEMeasurable (U n) P) (mv : ∀ n, AEMeasurable (V n) P)
    (hu : TendstoInMeasure P U atTop (fun _ => u)) (hv : TendstoInMeasure P V atTop (fun _ => v))
    (s : ℝ) :
    TendstoInMeasure P (fun n ω => s * (U n ω + V n ω)) atTop (fun _ => s * (u+v)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (aemeasurable_const.mul ((mu n).add (mv n))).aestronglyMeasurable)).2
  intro ns inc
  obtain ⟨r,hr,lim⟩ := (hu.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨t,ht,lim'⟩ := (hv.comp (inc.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r ∘ t,hr.comp ht,?_⟩
  filter_upwards [lim,lim'] with ω left right
  exact ((left.comp ht.tendsto_atTop).add right).const_mul s

omit [Fintype I] in
theorem Design.reverse (law : Design P (obs 0) x a y (prob z b))
    (mz : AEMeasurable (obs 0) P) :
    Design P (obs 0) x (fun r => 1-a r) (-y) (prob z (-b)) := by
  refine ⟨fun r => ?_,law.groups,measurable_const.sub law.assign,law.outcome.neg,
    law.moment.neg,law.mass,fun u => ?_⟩
  · rcases law.binary r with h|h <;> simp [h]
  · have ia := markedMoment mz law.groups u law.assign (Integrable.of_bound
      (law.assign.comp_aemeasurable mz).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rcases law.binary (obs 0 ω) with h|h <;> simp [h]))
    have iu := markedMoment mz law.groups u (measurable_const (a := (1:ℝ))) (integrable_const _)
    have eq (r) : mark x u (fun t => 1-a t) r =
        mark x u (fun _ => 1) r - mark x u a r := by unfold mark; split <;> simp
    rw [complementProb,mul_sub,mul_one,← law.balance]
    unfold pop
    simp_rw [eq]
    exact integral_sub iu ia

theorem conditionalUpper (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (law : Design P (obs 0) x a y (prob z b)) (hL : 1 ≤ L)
    (truth : Conditional P (obs 0) x a y (level L) (predictor w c))
    (logit : LogisticFit P obs x a z β) (fit : Fit P obs x a y z w L c β γ) :
    TendstoInMeasure P (estimate obs x a y z w L β γ) atTop
      (fun _ => target P (obs 0) x a y (prob z b) (predictor w c) L) := by
  obtain ⟨g,cert⟩ := truth.certificate law (ident 0).aemeasurable_fst
  exact upperConsistent indep ident law hL cert logit fit

/-- One side of msm_ate_bounds. For the upper endpoint use y=Y and
s=1. For the lower endpoint use y=-Y and s=-1. The control probability
is computed from the same fitted logit with reversed sign. -/
theorem ateEndpoint {d : K → ℝ} {η : ℕ → Ω → K → ℝ}
    (indep : iIndepFun obs P) (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (law : Design P (obs 0) x a y (prob z b)) (hL : 1 ≤ L)
    (treated : Conditional P (obs 0) x a y (level L) (predictor w c))
    (control : Conditional P (obs 0) x (fun r => 1-a r) (-y) (level L) (predictor w d))
    (logit : LogisticFit P obs x a z β)
    (tfit : Fit P obs x a y z w L c β γ)
    (cfit : Fit P obs x (fun r => 1-a r) (-y) z w L d (fun n ω => -β n ω) η)
    (s : ℝ) :
    TendstoInMeasure P (fun n ω => s * (estimate obs x a y z w L β γ n ω +
      estimate obs x (fun r => 1-a r) (-y) z w L (fun n ω => -β n ω) η n ω)) atTop
      (fun _ => s * (target P (obs 0) x a y (prob z b) (predictor w c) L +
        target P (obs 0) x (fun r => 1-a r) (-y) (prob z (-b)) (predictor w d) L)) := by
  exact pairLimit tfit.meas cfit.meas (conditionalUpper indep ident law hL treated logit tfit)
    (conditionalUpper indep ident (law.reverse (ident 0).aemeasurable_fst)
      hL control logit.control cfit) s

/-- Values of the treated minus control contrast from pairs of
calibrated weights, one for each observed arm. -/
def contrasts (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ) (p : I → ℝ) (L : ℝ) :=
  {v | ∃ W V, Admissible P Z x a p L W ∧
    Admissible P Z x (fun r => 1-a r) (fun u => 1-p u) L V ∧
    weighted P Z x a y W - weighted P Z x (fun r => 1-a r) y V = v}

omit [MeasurableSpace S] [IsProbabilityMeasure P] in
theorem weightedNeg (Z : Ω → S) (x : S → I) (a y : S → ℝ) (W : I → S → ℝ) :
    weighted P Z x a (-y) W = -weighted P Z x a y W := by
  unfold weighted
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold pop
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [mark,Pi.neg_apply,mul_neg]
  split <;> simp

theorem sharpUpper {q r : I → ℝ}
    (mz : AEMeasurable (obs 0) P) (law : Design P (obs 0) x a y (prob z b)) (hL : 1 ≤ L)
    (treated : Conditional P (obs 0) x a y (level L) q)
    (control : Conditional P (obs 0) x (fun s => 1-a s) (-y) (level L) r) :
    IsGreatest (contrasts P (obs 0) x a y (prob z b) L)
      (target P (obs 0) x a y (prob z b) q L +
        target P (obs 0) x (fun s => 1-a s) (-y) (prob z (-b)) r L) := by
  have inside (e : J → ℝ) (u) : prob z e u ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩
  have one := treated.sharp law mz (inside b) hL
  have zero := control.sharp (law.reverse mz) mz (inside (-b)) hL
  have comp : (fun u => 1-prob z b u) = prob z (-b) := funext fun u => (complementProb z b u).symm
  unfold contrasts
  rw [comp]
  constructor
  · obtain ⟨W,ok,hW⟩ := one.1
    obtain ⟨V,good,hV⟩ := zero.1
    refine ⟨W,V,ok,good,?_⟩
    rw [← hW,← hV,weightedNeg,sub_eq_add_neg]
  · rintro _ ⟨W,V,ok,good,rfl⟩
    rw [sub_eq_add_neg,← weightedNeg]
    exact add_le_add (one.2 ⟨W,ok,rfl⟩) (zero.2 ⟨V,good,rfl⟩)

theorem sharpLower {q r : I → ℝ}
    (mz : AEMeasurable (obs 0) P) (law : Design P (obs 0) x a y (prob z b)) (hL : 1 ≤ L)
    (treated : Conditional P (obs 0) x a (-y) (level L) q)
    (control : Conditional P (obs 0) x (fun s => 1-a s) y (level L) r) :
    IsLeast (contrasts P (obs 0) x a y (prob z b) L)
      (-(target P (obs 0) x a (-y) (prob z b) q L +
        target P (obs 0) x (fun s => 1-a s) y (prob z (-b)) r L)) := by
  have neg : Design P (obs 0) x a (-y) (prob z b) :=
    ⟨law.binary,law.groups,law.assign,law.outcome.neg,law.moment.neg,law.mass,law.balance⟩
  have top := sharpUpper mz neg hL treated (r := r) (by rw [neg_neg]; exact control)
  rw [neg_neg] at top
  constructor
  · obtain ⟨W,V,ok,good,eq⟩ := top.1
    exact ⟨W,V,ok,good,by rw [← eq,weightedNeg,weightedNeg]; ring⟩
  · rintro _ ⟨W,V,ok,good,rfl⟩
    have eq := top.2 ⟨W,V,ok,good,rfl⟩
    rw [weightedNeg,weightedNeg] at eq
    linarith

end
end CausalEconometrics.ProfileInference.Quantile
