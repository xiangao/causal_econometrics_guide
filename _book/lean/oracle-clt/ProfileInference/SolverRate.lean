import ProfileInference.Approximate

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {z : I → J → ℝ} {x : I → K → ℝ} {p a y : I → ℝ} {L : ℝ}

def treatedProb (z : I → J → ℝ) (i : I) (b : J → ℝ) := prob z b i
def untreatedProb (z : I → J → ℝ) (i : I) (b : J → ℝ) := 1 - prob z b i

structure Solution (J K : Type*) where
  beta : J → ℝ
  first : K → ℝ
  second : K → ℝ

def numerical (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (r : Solution J K) (q : I → ℝ) :=
  computed (treatedProb z) x a y L r.first (q,r.beta) +
    computed (untreatedProb z) x (1-a) (-y) L r.second (q,r.beta)

structure Accurate (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (r : Solution J K) (q : I → ℝ) (ε : ℝ) : Prop where
  residual : ‖score z a (q,r.beta)‖ ≤ ε
  first : Checked x y L (mass (treatedProb z) a (q,r.beta)) r.first ε
  second : Checked x (-y) L (mass (untreatedProb z) (1-a) (q,r.beta)) r.second ε

structure Reference (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (p : I → ℝ) : Prop where
  level_ok : 1 ≤ L
  smooth : ContDiffAt ℝ 1 (endpoint z x a y L) p
  first : Benchmark (treatedProb z) x a y L p (logit z a p)
  second : Benchmark (untreatedProb z) x (1-a) (-y) L p (logit z a p)

theorem Regular.reference (h : Regular z x a y L p) (design : Design z a p) :
    Reference z x a y L p where
  level_ok := h.level_ok
  smooth := h.smooth design
  first := Stable.benchmark (f := logit z a) h.treated design.first
    (fun i => (probSmooth z i).contDiffAt)
  second := Stable.benchmark (f := logit z a) h.untreated design.second
    (fun i => contDiffAt_const.sub (probSmooth z i).contDiffAt)

/-- Solver errors are negligible at the given diverging scale. No rate
or even uniqueness of the returned quantile coefficients is needed. -/
theorem solverRate (design : Design z a p) (ref : Reference z x a y L p)
    {q : ℕ → I → ℝ} {r : ℕ → Solution J K} {ε s : ℕ → ℝ}
    (lim : Tendsto q atTop (𝓝 p)) (nn : ∀ n, 0 ≤ s n) (top : Tendsto s atTop atTop)
    (small : Tendsto (fun n => s n * ε n) atTop (𝓝 0))
    (ok : ∀ᶠ n in atTop, Accurate z x a y L (r n) (q n) (ε n) ∨ 1 ≤ ε n) :
    Tendsto (fun n => s n * (numerical z x a y L (r n) (q n) -
      endpoint z x a y L (q n))) atTop (𝓝 0) := by
  let β := fun n => (r n).beta
  have tol := unscale top small
  have good : ∀ᶠ n in atTop, Accurate z x a y L (r n) (q n) (ε n) := by
    filter_upwards [ok,tol.eventually (gt_mem_nhds zero_lt_one)] with n pass hn
    exact pass.resolve_right (not_le.mpr hn)
  have st : Tendsto (fun n => score z a (q n,β n)) atTop (𝓝 0) :=
    squeeze_zero_norm' (good.mono fun _ h => h.residual) tol
  obtain ⟨C,cn,localBound⟩ := design.toLogistic.errorBound
  have rate : Tendsto (fun n => s n * ‖β n - logit z a (q n)‖) atTop (𝓝 0) := by
    have ub := small.const_mul C
    rw [mul_zero] at ub
    apply squeeze_zero_norm' _ ub
    filter_upwards [good,(lim.prodMk_nhds st).eventually localBound] with n hn le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn n) (norm_nonneg _)),mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le _ rfl).trans
      (mul_le_mul_of_nonneg_left hn.residual cn)) (nn n)
  have fit := design.toLogistic.smooth.continuousAt.tendsto.comp lim
  have dif : Tendsto (fun n => β n - logit z a (q n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (unscale top rate)
  have est : Tendsto β atTop (𝓝 (logit z a p)) := by
    simpa [Function.comp_def] using dif.add fit
  have first := armRate (f := logit z a) (E := treatedProb z) (c := fun n => (r n).first)
    design.first (fun i => (probSmooth z i).contDiffAt) ref.level_ok ref.first
    lim fit est nn small rate (good.mono fun _ h => h.first)
  have second := armRate (f := logit z a) (E := untreatedProb z) (c := fun n => (r n).second)
    design.second (fun i => contDiffAt_const.sub (probSmooth z i).contDiffAt)
    ref.level_ok ref.second lim fit est nn small rate (good.mono fun _ h => h.second)
  have sum := first.add second
  rw [add_zero] at sum
  apply sum.congr
  intro n
  rw [← mul_add,sub_add_sub_comm]
  rfl

end
end CausalEconometrics.Regression
