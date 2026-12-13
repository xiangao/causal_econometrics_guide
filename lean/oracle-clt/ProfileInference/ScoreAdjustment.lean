import ProfileInference.ScorePath
import ProfileInference.ScoreFourth

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν ρ : Measure ℝ}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {k l : ℝ}
  {x : Ω → Vec I} {d : Vec I} {A : Vec (I × I) →L[ℝ] ℝ}

def shifted (A : Vec (I × I) →L[ℝ] ℝ) (x : Ω → Vec I) (d : Vec I) (w : Ω × ℝ) :=
  A (pair (x w.1 + w.2 • d))

omit [Fintype I] in
theorem Fourth.change (h : Fourth ν k) (g : Fourth ρ l)
    (hn : MemLp (shifted A x d) 2 (P.prod ν))
    (hg : MemLp (shifted A x d) 2 (P.prod ρ))
    (en : (∫ w, shifted A x d w ∂P.prod ν) = 0)
    (eg : (∫ w, shifted A x d w ∂P.prod ρ) = 0) :
    Var[shifted A x d; P.prod ν] = Var[shifted A x d; P.prod ρ] +
      (k-l) * (A (pair d))^2 := by
  rw [variance_eq_sub hn,variance_eq_sub hg,en,eg]
  simp only [Pi.pow_apply]
  rw [integral_prod _ hn.integrable_sq,
    integral_prod _ hg.integrable_sq]
  have e (w : Ω) : (∫ z, (shifted A x d (w,z))^2 ∂ν) =
      (∫ z, (shifted A x d (w,z))^2 ∂ρ) + (k-l) * (A (pair d))^2 := by
    simp only [shifted,quadratic,h.square,g.square]
    ring
  simp_rw [e]
  rw [integral_add hg.integrable_sq.integral_prod_left (integrable_const _)]
  simp

variable {F : Score (I × I) J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec (I × I)}

theorem Regular.adjustment (r : Regular F c θ μ) {p : ℝ → Vec J} {u : Vec J}
    (hp : p 0 = θ) (dp : HasDerivAt p u 0)
    (root : ∀ᶠ t in 𝓝 0, F (p t) (μ + t • pair d) = 0)
    (h : Fourth ν k) (g : Fourth ρ l)
    {X Y : ℕ → Ω × ℝ → Vec (I × I)}
    (sx : Sample (P.prod ν) X μ) (sy : Sample (P.prod ρ) Y μ)
    (ex : ∀ w, X 0 w = pair (x w.1 + w.2 • d))
    (ey : ∀ w, Y 0 w = pair (x w.1 + w.2 • d)) :
    variance (P.prod ν) X F c θ μ = variance (P.prod ρ) Y F c θ μ +
      (k-l) * (fderiv ℝ c θ u)^2 := by
  let B := influence F c θ μ
  have a : (fun w => B (X 0 w)) = shifted B x d := by ext; simp [ex,shifted]
  have b : (fun w => B (Y 0 w)) = shifted B x d := by ext; simp [ey,shifted]
  have mx : MemLp (fun w => B (X 0 w)) 2 (P.prod ν) := sx.moment.continuousLinearMap_comp B
  have my : MemLp (fun w => B (Y 0 w)) 2 (P.prod ρ) := sy.moment.continuousLinearMap_comp B
  have ax := sx.center r.centerIF
  have ay := sy.center r.centerIF
  unfold variance
  rw [← r.path hp dp root]
  change Var[fun w => B (X 0 w); P.prod ν] = Var[fun w => B (Y 0 w); P.prod ρ] + _
  rw [a,b]
  rw [a] at mx
  rw [b] at my
  exact h.change g mx my (by rw [← a]; exact ax) (by rw [← b]; exact ay)

end
end CausalEconometrics.QMLInference
