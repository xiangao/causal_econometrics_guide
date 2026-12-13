module
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Basic.Real.Basic

@[expose] public section
open Matrix
namespace CausalEconometrics.BCF
noncomputable section
variable {I A B : Type} [Fintype I] (U : Matrix I A ℝ) (V : Matrix I B ℝ)

def centered (D e : I → ℝ) := Matrix.of fun i j => (D i - e i) * V i j

/-- For leaf indicators this is observed minus expected treatment
count in each intersection of a moderator and a prognostic leaf. -/
theorem intersections (D e : I → ℝ) :
    (centered V D e)ᵀ * U = 0 ↔
      ∀ j k, ∑ i, (D i - e i) * V i j * U i k = 0 := by
  constructor
  · exact fun h j k => congrFun (congrFun h j) k
  intro h
  exact Matrix.ext h

end
end CausalEconometrics.BCF
