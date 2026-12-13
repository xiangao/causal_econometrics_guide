import ProfileInference.Sampling

namespace CausalEconometrics.ProfileInference

open Influence
open Filter MeasureTheory
open scoped Topology
noncomputable section
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

/-- Regroup a row-level score equation without dividing by cell counts. -/
theorem groupedScore (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (g m : I → ℝ) :
    scoreMean n (fun i => g (x i) * (a i * m (x i) - y i)) =
      ∑ u, g u * (cell n x a u * m u - cell n x y u) := by
  rw [meanByCell _ x]
  apply Finset.sum_congr rfl
  intro u _
  simp only [cell,scoreMean,div_mul_eq_mul_div,← sub_div,← mul_div_assoc,
    Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u <;> simp [h]

/-- In R, the design for the linear mean includes all baseline columns
and their treatment interactions. With an intercept column this also
includes the treatment main effect. -/
structure RowEquations (x : ℕ → I) (a y : ℕ → ℝ) (n : ℕ)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (base shift : L → ℝ) : Prop where
  logit : ∀ j, ∑ i ∈ Finset.range n, z (x i) j * (prob z b (x i) - a i) = 0
  main : ∀ j, ∑ i ∈ Finset.range n, w (x i) j *
    (predictor w base (x i) + a i * predictor w shift (x i) - y i) = 0
  interaction : ∀ j, ∑ i ∈ Finset.range n, a i * w (x i) j *
    (predictor w base (x i) + a i * predictor w shift (x i) - y i) = 0

/-- The logistic score and the two blocks of the joint normal equations
imply all three profile equations used in the coverage proof. -/
theorem RowEquations.toProfiles {x : ℕ → I} {a y : ℕ → ℝ} {n : ℕ}
    {z : I → J → ℝ} {w : I → L → ℝ} {b : J → ℝ} {base shift : L → ℝ}
    (eq : RowEquations x a y n z w b base shift) (binary : ∀ i, a i = 0 ∨ a i = 1) :
    Fits x a y n z w b (base+shift) ∧
      ∀ j, ∑ u, w u j * (cell n x (fun i => 1-a i) u * predictor w base u -
        cell n x (fun i => (1-a i) * y i) u) = 0 := by
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,fun j => ?_⟩
  · refine (groupedScore n x (fun _ => 1) a (fun u => z u j) (prob z b)).symm.trans ?_
    simp only [scoreMean,one_mul,eq.logit,zero_div]
  · rw [← groupedScore n x a (fun i => a i * y i) (fun u => w u j) (predictor w (base+shift))]
    unfold scoreMean
    apply div_eq_zero_iff.mpr
    left
    convert eq.interaction j using 1
    apply Finset.sum_congr rfl
    intro i _
    rcases binary i with h|h <;> simp [h,predictor,add_mul,Finset.sum_add_distrib]
  · rw [← groupedScore n x (fun i => 1-a i) (fun i => (1-a i)*y i) (fun u => w u j)
      (predictor w base)]
    unfold scoreMean
    apply div_eq_zero_iff.mpr
    left
    have h := sub_eq_zero.mpr ((eq.main j).trans (eq.interaction j).symm)
    rw [← Finset.sum_sub_distrib] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rcases binary i with hi|hi <;> simp [hi]

omit [Fintype I] [DecidableEq I] in
theorem complementProb (z : I → J → ℝ) (b : J → ℝ) (u : I) :
    prob z (-b) u = 1 - prob z b u := by
  simp [prob,predictor,Finset.sum_neg_distrib,Real.sigmoid_neg]

/-- The three blocks of average equations in the joint regression. -/
def logitScore (x : ℕ → I) (a : ℕ → ℝ) (n : ℕ) (z : I → J → ℝ) (b : J → ℝ) (j : J) :=
  scoreMean n (fun i => z (x i) j * (prob z b (x i) - a i))

def outcomeScore (x : ℕ → I) (a y mult : ℕ → ℝ) (n : ℕ) (w : I → L → ℝ)
    (base shift : L → ℝ) (j : L) :=
  scoreMean n (fun i => mult i * w (x i) j *
    (predictor w base (x i) + a i * predictor w shift (x i) - y i))

/-- Turn convergence of the three scaled row equations into the two
arm limits. The control equation is the main score minus the interaction. -/
theorem rowLimits (x : ℕ → I) (a y : ℕ → ℝ) (binary : ∀ i, a i = 0 ∨ a i = 1)
    (ns : ℕ → ℕ) (z : I → J → ℝ) (w : I → L → ℝ)
    (β : ℕ → J → ℝ) (base shift : ℕ → L → ℝ)
    (logit : ∀ j, Tendsto (fun n => scale (ns n) * logitScore x a (ns n) z (β n) j) atTop (𝓝 0))
    (main : ∀ j, Tendsto (fun n => scale (ns n) *
      outcomeScore x a y (fun _ => 1) (ns n) w (base n) (shift n) j) atTop (𝓝 0))
    (inter : ∀ j, Tendsto (fun n => scale (ns n) *
      outcomeScore x a y a (ns n) w (base n) (shift n) j) atTop (𝓝 0)) :
    FitLimits x a y ns z w β (base+shift) ∧
    FitLimits x (fun i => 1-a i) y ns z w (fun n => -β n) base := by
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,⟨fun j => ?_,fun j => ?_⟩⟩
  · apply (logit j).congr
    intro n
    rw [← groupedScore (ns n) x (fun _ => 1) a (fun u => z u j) (prob z (β n))]
    simp [logitScore]
  · apply (inter j).congr
    intro n
    rw [← groupedScore (ns n) x a (fun i => a i*y i) (fun u => w u j) (predictor w ((base+shift) n))]
    congr 1
    unfold outcomeScore
    apply congrArg (scoreMean (ns n))
    funext i
    rcases binary i with h|h <;> simp [h,predictor,add_mul,Finset.sum_add_distrib]
  · have lim := (logit j).neg
    rw [neg_zero] at lim
    apply lim.congr
    intro n
    rw [← groupedScore (ns n) x (fun _ => 1) (fun i => 1-a i) (fun u => z u j) (prob z (-β n))]
    simp only [logitScore,scoreMean,complementProb,one_mul,← mul_neg,← neg_div,
      ← Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring
  · have lim := (main j).sub (inter j)
    rw [sub_zero] at lim
    apply lim.congr
    intro n
    rw [← groupedScore (ns n) x (fun i => 1-a i) (fun i => (1-a i)*y i)
      (fun u => w u j) (predictor w (base n))]
    simp only [outcomeScore,scoreMean,← mul_sub,← sub_div,← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rcases binary i with h|h <;> simp [h]

variable {Ω S : Type*} [MeasurableSpace Ω]

def logitRows (obs : ℕ → Ω → S) (x : S → I) (a : S → ℝ)
    (z : I → J → ℝ) (β : ℕ → Ω → J → ℝ) (j : J) (n : ℕ) (ω : Ω) :=
  scale n * logitScore (fun i => x (obs i ω)) (fun i => a (obs i ω)) n z (β n ω) j

def outcomeRows (obs : ℕ → Ω → S) (x : S → I) (a y mult : S → ℝ)
    (w : I → L → ℝ) (base shift : ℕ → Ω → L → ℝ) (j : L) (n : ℕ) (ω : Ω) :=
  scale n * outcomeScore (fun i => x (obs i ω)) (fun i => a (obs i ω))
    (fun i => y (obs i ω)) (fun i => mult (obs i ω)) n w (base n ω) (shift n ω) j

/-- Each average feature score, multiplied by n^(1/4), tends to zero
in probability. This is a requirement on the returned coefficients. -/
structure RowAccuracy (P : Measure Ω) (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (β : ℕ → Ω → J → ℝ)
    (base shift : ℕ → Ω → L → ℝ) : Prop where
  logit : ∀ j, TendstoInMeasure P (logitRows obs x a z β j) atTop 0
  main : ∀ j, TendstoInMeasure P (outcomeRows obs x a y (fun _ => 1) w base shift j) atTop 0
  interaction : ∀ j, TendstoInMeasure P (outcomeRows obs x a y a w base shift j) atTop 0

variable {P : Measure Ω} {obs : ℕ → Ω → S} {x : S → I} {a y : S → ℝ}
    {z : I → J → ℝ} {w : I → L → ℝ} {β : ℕ → Ω → J → ℝ} {base shift : ℕ → Ω → L → ℝ}

theorem RowAccuracy.arms (fit : RowAccuracy P obs x a y z w β base shift)
    (binary : ∀ t, a t = 0 ∨ a t = 1) :
    Approximates P obs x a y z w β (base+shift) ∧
    Approximates P obs x (fun t => 1-a t) y z w (fun n ω => -β n ω) base := by
  have joint (ns : ℕ → ℕ) (inc : StrictMono ns) :
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P,
        let group := fun i => x (obs i ω)
        let arm := fun i => a (obs i ω)
        let out := fun i => y (obs i ω)
        FitLimits group arm out (ns ∘ t) z w (fun j => β (ns (t j)) ω)
          (fun j => (base+shift) (ns (t j)) ω) ∧
        FitLimits group (fun i => 1-arm i) out (ns ∘ t) z w (fun j => -β (ns (t j)) ω)
          (fun j => base (ns (t j)) ω) := by
    obtain ⟨r,hr,l⟩ := simultaneous P _ fit.logit ns inc
    obtain ⟨s,hs,m⟩ := simultaneous P _ fit.main (ns ∘ r) (inc.comp hr)
    obtain ⟨t,ht,i⟩ := simultaneous P _ fit.interaction (ns ∘ r ∘ s) (inc.comp (hr.comp hs))
    refine ⟨r ∘ s ∘ t,hr.comp (hs.comp ht),?_⟩
    filter_upwards [l,m,i] with ω hl hm hi
    let k := ns ∘ r ∘ s ∘ t
    exact rowLimits (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
      (fun i => binary (obs i ω)) k z w (fun j => β (k j) ω)
      (fun j => base (k j) ω) (fun j => shift (k j) ω)
      (fun j => (hl j).comp (hs.comp ht).tendsto_atTop)
      (fun j => (hm j).comp ht.tendsto_atTop) hi
  constructor <;> intro ns inc <;> obtain ⟨t,ht,lim⟩ := joint ns inc
  · exact ⟨t,ht,lim.mono fun _ h => h.1⟩
  · exact ⟨t,ht,lim.mono fun _ h => h.2⟩

/-- A check on the *unscaled* mean residuals at a particular sample size. -/
structure WithinTolerance (x : ℕ → I) (a y : ℕ → ℝ) (n : ℕ)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (base shift : L → ℝ)
    (tol : ℝ) : Prop where
  logit : ∀ j, |logitScore x a n z b j| ≤ tol
  main : ∀ j, |outcomeScore x a y (fun _ => 1) n w base shift j| ≤ tol
  interaction : ∀ j, |outcomeScore x a y a n w base shift j| ≤ tol

omit [Fintype I] [DecidableEq I] in
theorem RowAccuracy.ofTolerance (tol : ℕ → ℝ)
    (rate : Tendsto (fun n => scale n * tol n) atTop (𝓝 0))
    (rare : Tendsto (fun n => P {ω | ¬ WithinTolerance (fun i => x (obs i ω))
      (fun i => a (obs i ω)) (fun i => y (obs i ω)) n z w
      (β n ω) (base n ω) (shift n ω) (tol n)}) atTop (𝓝 0)) :
    RowAccuracy P obs x a y z w β base shift := by
  let ok := fun n ω => WithinTolerance (fun i => x (obs i ω))
    (fun i => a (obs i ω)) (fun i => y (obs i ω)) n z w
    (β n ω) (base n ω) (shift n ω) (tol n)
  have small (v : ℕ → Ω → ℝ) (bound : ∀ n ω, ok n ω → |v n ω| ≤ tol n) :
      TendstoInMeasure P (fun n ω => scale n * v n ω) atTop 0 := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε pos
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rare
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [rate.eventually (gt_mem_nhds pos)] with n hn
    apply measure_mono
    intro ω hw good
    have hs : 0 ≤ scale n := Real.sqrt_nonneg _
    simp only [Set.mem_ofPred_eq,Pi.zero_apply,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hs] at hw
    exact (not_lt.mpr (hw.trans (mul_le_mul_of_nonneg_left (bound n ω good) hs))) hn
  constructor
  · intro j
    exact small (fun n ω => logitScore (fun i => x (obs i ω)) (fun i => a (obs i ω))
      n z (β n ω) j) (fun _ _ h => h.logit j)
  · intro j
    exact small (fun n ω => outcomeScore (fun i => x (obs i ω)) (fun i => a (obs i ω))
      (fun i => y (obs i ω)) (fun _ => 1) n w (base n ω) (shift n ω) j) (fun _ _ h => h.main j)
  · intro j
    exact small (fun n ω => outcomeScore (fun i => x (obs i ω)) (fun i => a (obs i ω))
      (fun i => y (obs i ω)) (fun i => a (obs i ω)) n w (base n ω) (shift n ω) j)
      (fun _ _ h => h.interaction j)

/-- A concrete sufficient tolerance for the mean equations. -/
theorem rootTolerance :
    Tendsto (fun n : ℕ => scale n * (1 / Real.sqrt n)) atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop scaleTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < scale n := by unfold scale; positivity
  have eq : scale n ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [← eq]
  field_simp

end
end CausalEconometrics.ProfileInference
