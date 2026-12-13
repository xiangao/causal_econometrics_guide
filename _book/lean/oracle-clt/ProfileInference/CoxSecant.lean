import ProfileInference.CoxCross

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem segmentLimit {b : J → ℝ} {c : ℕ → J → ℝ} (l : Tendsto c atTop (𝓝 b))
    (t : ℕ → ℝ) (p : ∀ n, t n ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => b+t n • (c n-b)) atTop (𝓝 b) := by
  have k : Tendsto (fun n => t n • (c n-b)) atTop (𝓝 0) := by
    have d := l.sub_const b
    rw [sub_self] at d
    apply squeeze_zero_norm' _ (show Tendsto (fun n => ‖c n-b‖) atTop (𝓝 0) by simpa using d.norm)
    filter_upwards with n
    rw [norm_smul,Real.norm_of_nonneg (p n).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (p n).2
  simpa using k.const_add b

namespace Design
variable {Z : Type} (D : Design Z J) (z : ℕ → Z)

omit [DecidableEq J] in
theorem secant {r : ℕ → ℝ} {n : ℕ} (a : Valid r n) (b c : J → ℝ) (j : J) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, lin (D.hessian z r n (b+t • (c-b)) j) (c-b) =
      D.scores z r n b j - D.scores z r n c j := by
  have h (t : ℝ) := D.matrixDeriv z a b (c-b) t j
  have k : Continuous (fun s : ℝ => D.scores z r n (b+s • (c-b)) j) :=
    continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one k.continuousOn (fun s _ => h s)
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel,sub_zero,div_one] at e
  exact ⟨t,Set.Ioo_subset_Icc_self ht,by linarith⟩

def rootScore (r : ℕ → ℝ) (n : ℕ) (b : J → ℝ) (j : J) :=
  Real.sqrt n * D.scores z r n b j

omit [Fintype J] [DecidableEq J] in
theorem combine {A : ℕ → (J → ℝ) → Matrix J J ℝ} {H : Matrix J J ℝ} {b : J → ℝ}
    (M : ∀ u : ℕ → J → ℝ, Tendsto u atTop (𝓝 b) → Tendsto (fun n => A n (u n)) atTop (𝓝 H))
    (v : J → ℕ → J → ℝ) (h : ∀ j, Tendsto (v j) atTop (𝓝 b)) :
    Tendsto (fun n => Matrix.of (fun j k => A n (v j n) j k)) atTop (𝓝 H) := by
  refine tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (fun k => ?_))
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (M (v j) (h j)) j) k

omit [DecidableEq J] in
theorem vectorEq (A : Matrix J J ℝ) (x y v : J → ℝ) (a : ℝ)
    (e : ∀ j, lin (A j) v = x j-y j) :
    A *ᵥ (a • v) = (fun j => a*x j) - (fun j => a*y j) := by
  have h : A *ᵥ v = x-y := funext e
  rw [Matrix.mulVec_smul,h,smul_sub]
  rfl

omit [DecidableEq J] in
theorem matrixStep {b : J → ℝ} {c : ℕ → J → ℝ} {H : Matrix J J ℝ}
    (A : ℕ → (J → ℝ) → Matrix J J ℝ) (x y : ℕ → J → ℝ)
    (step : ∀ n j, ∃ t ∈ Set.Icc (0:ℝ) 1, lin (A n (b+t • (c n-b)) j) (c n-b) = x n j-y n j)
    (l : Tendsto c atTop (𝓝 b))
    (localInfo : ∀ u : ℕ → J → ℝ, Tendsto u atTop (𝓝 b) →
      Tendsto (fun n => A n (u n)) atTop (𝓝 H)) :
    ∃ G : ℕ → Matrix J J ℝ, Tendsto G atTop (𝓝 H) ∧
      ∀ n, G n *ᵥ (Real.sqrt n • (c n-b)) =
        (fun j => Real.sqrt n * x n j) - (fun j => Real.sqrt n * y n j) := by
  choose t ht e using step
  let v j n := b + t n j • (c n-b)
  have g (j) : Tendsto (v j) atTop (𝓝 b) := segmentLimit l (fun n => t n j) (fun n => ht n j)
  refine ⟨_,combine localInfo v g,fun n => ?_⟩
  exact vectorEq (Matrix.of fun j k => A n (v j n) j k) (x n) (y n) (c n-b) (Real.sqrt n) (e n)

end Design

end
end CausalEconometrics.Cox
