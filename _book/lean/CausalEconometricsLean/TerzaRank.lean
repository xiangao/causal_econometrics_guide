import CausalEconometricsLean.TerzaIndex

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

open PoissonIV

theorem falling : StrictAnti mills :=
  strictAnti_of_deriv_neg (fun x => (standardNormalMillsStrict x).2)

theorem ordered (d : Bool) : StrictAnti (residual d) := by
  intro u v huv
  cases d
  · exact neg_lt_neg (falling (neg_lt_neg huv))
  · exact falling huv

/-- Variation in the probit index within a treatment arm with the
same remaining structural index identifies the scalar correction. -/
theorem contrast (d : Bool) {x y : ℝ} (lt : x < y) :
    StrictAnti (fun r => offset d y r - offset d x r) := by
  apply strictAnti_of_deriv_neg
  intro r
  rw [((gradient d y r).sub (gradient d x r)).deriv,slope,slope]
  exact sub_neg.mpr (add_lt_add_left (ordered d (add_lt_add_right lt r)) _)

theorem identify (d : Bool) {x y r s a b : ℝ} (lt : x < y)
    (u : exp (a + offset d x r) = exp (b + offset d x s))
    (v : exp (a + offset d y r) = exp (b + offset d y s)) :
    r = s ∧ a = b := by
  have h := exp_injective u
  have k := exp_injective v
  have t : r = s := (contrast d lt).injective (by linarith)
  rw [t] at h
  exact ⟨t,add_right_cancel h⟩

def bit (d : Bool) : ℝ := if d then 1 else 0

/-- If each arm has its own constant index, the intercept and slope
can absorb any change in the proposed dependence coefficient. -/
theorem flat (x : Bool → ℝ) (a b r s : ℝ) :
    ∃ c f : ℝ, ∀ d, a + b * bit d + offset d (x d) r =
      c + f * bit d + offset d (x d) s := by
  let Δ (d : Bool) := offset d (x d) r - offset d (x d) s
  refine ⟨a + Δ false,b + Δ true - Δ false,?_⟩
  intro d
  cases d <;> simp [bit,Δ] <;> ring

variable {I : Type} (d : I → Bool) (x : I → ℝ)
def adjust (r : ℝ) : I → ℝ := fun i => offset (d i) (x i) r

/-- Exact criterion for global identification modulo any linear controls
and unit effects. Use positive-total units when profiling a sample. -/
theorem distinguish (U : Submodule ℝ (I → ℝ)) (r s : ℝ) :
    (∃ a ∈ U, ∃ b ∈ U, a + adjust d x r = b + adjust d x s) ↔
    adjust d x r - adjust d x s ∈ U := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    rw [show adjust d x r - adjust d x s = b - a by
      rw [show adjust d x r = (b + adjust d x s) - a by rw [← h]; abel]; abel]
    exact U.sub_mem hb ha
  · intro h
    exact ⟨0,U.zero_mem,_,h,by rw [zero_add,sub_add_cancel]⟩

theorem contrastRank (U : Submodule ℝ (I → ℝ)) {i j : I} (same : d i = d j)
    (lt : x i < x j) (pair : ∀ a ∈ U, a i = a j) {r s : ℝ}
    (fit : adjust d x r - adjust d x s ∈ U) : r = s := by
  have h := pair _ fit
  simp only [Pi.sub_apply,adjust,same] at h
  exact (contrast (d j) lt).injective (by linarith)

end
end CausalEconometrics.Terza
