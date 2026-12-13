import CausalEconometricsLean.TerzaBound

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

variable {I J : Type} [Fintype I] (d : I → Bool) (x y : I → ℝ)
  (U : Submodule ℝ (I → ℝ))

def floorAt (m : I → ℝ) (s δ : ℝ) :=
  base d x y m s - |rate d x (m-y) s| * δ - negativeMass y m*δ^2/2

/-- The retained cells cover every candidate competitive with the incumbent.
No uniqueness or first-order condition for the outer optimization is needed. -/
theorem bracket (center radius : J → ℝ) (m : J → I → ℝ)
    (valid : ∀ j, feasible y U (m j))
    (cover : ∀ r ∈ Icc (-2 : ℝ) 2, ∃ j, |r-center j| ≤ radius j)
    (A B upper : ℝ)
    (retain : ∀ j, floorAt d x y (m j) (center j) (radius j) ≤ upper →
      A ≤ center j - radius j ∧ center j + radius j ≤ B)
    {a : I → ℝ} (ha : a ∈ U) {r : ℝ} (hr : r ∈ Icc (-2 : ℝ) 2)
    (good : loss d x y a r ≤ upper) : r ∈ Icc A B := by
  obtain ⟨j,hj⟩ := cover r hr
  have b := retain j ((cell d x y U (valid j) ha hj).trans good)
  obtain ⟨l,u⟩ := abs_le.mp hj
  constructor <;> linarith

theorem suboptimality (center radius : J → ℝ) (m : J → I → ℝ)
    (valid : ∀ j, feasible y U (m j))
    (cover : ∀ r ∈ Icc (-2 : ℝ) 2, ∃ j, |r-center j| ≤ radius j)
    (inc : I → ℝ) (t ε : ℝ)
    (lower : ∀ j, loss d x y inc t - ε ≤ floorAt d x y (m j) (center j) (radius j))
    {a : I → ℝ} (ha : a ∈ U) {r : ℝ} (hr : r ∈ Icc (-2 : ℝ) 2) :
    loss d x y inc t ≤ loss d x y a r + ε := by
  obtain ⟨j,hj⟩ := cover r hr
  exact sub_le_iff_le_add.mp ((lower j).trans (cell d x y U (valid j) ha hj))

omit [Fintype I] in
/-- The constant r²/2 can always be included in an intercept. -/
theorem dropConstant (a : I → ℝ) (r : ℝ) (i : I) :
    a i + offset (d i) (x i) r = (a i + r^2/2) +
      (log (prob (d i) (x i+r)) - log (prob (d i) (x i))) := by
  rw [index]
  ring

end
end CausalEconometrics.Terza
