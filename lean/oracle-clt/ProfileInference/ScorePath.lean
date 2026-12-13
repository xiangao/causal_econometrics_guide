import ProfileInference.ScoreGradient

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}

/-- Perturb the population moments along a variance component. The
parameter curve may include a transformation such as a log variance. -/
theorem Regular.path (h : Regular F c θ μ) {p : ℝ → Vec J} {u : Vec J} {γ : Vec I}
    (hp : p 0 = θ) (dp : HasDerivAt p u 0)
    (root : ∀ᶠ t in 𝓝 0, F (p t) (μ + t • γ) = 0) :
    influence F c θ μ γ = fderiv ℝ c θ u := by
  subst θ
  have hm : HasDerivAt (fun t : ℝ => μ + t • γ) γ 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const γ).const_add μ
  have hf := ((h.smooth.differentiable one_ne_zero (p 0)).hasFDerivAt.comp_hasDerivAt 0 dp)
  have z := hf.clm_apply hm
  have e : HasDerivAt (fun _ : ℝ => (0 : Vec J)) _ 0 :=
    z.congr_of_eventuallyEq (Filter.EventuallyEq.symm root)
  have ez := e.unique (hasDerivAt_const _ _)
  have q := (hf.clm_apply (hasDerivAt_const (0 : ℝ) μ)).unique
    ((breadDerivative h.smooth (p 0) μ).comp_hasDerivAt 0 dp)
  simp only [Function.comp_apply,zero_smul,add_zero,map_zero] at ez q
  rw [q] at ez
  have id : F (p 0) γ = -(bread F (p 0) μ u) := eq_neg_of_add_eq_zero_right ez
  simp [influence,sensitivity,id,h.rank.inverse_apply_self]

def mixed (x d : Vec I) (ij : I × I) := x ij.1 * d ij.2 + d ij.1 * x ij.2

omit [Fintype I] in
theorem pairShift (x d : Vec I) (z : ℝ) :
    pair (x + z • d) = pair x + z • mixed x d + z^2 • pair d := by
  ext ij
  simp only [pair,mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] in
theorem quadratic (A : Vec (I × I) →L[ℝ] ℝ) (x d : Vec I) (z : ℝ) :
    A (pair (x + z • d)) = A (pair x) + A (mixed x d) * z + A (pair d) * z^2 := by
  simp only [pairShift,map_add,map_smul,smul_eq_mul]
  ring

end
end CausalEconometrics.QMLInference
