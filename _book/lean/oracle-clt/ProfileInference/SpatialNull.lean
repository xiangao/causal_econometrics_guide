import ProfileInference.SpatialScore

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

namespace Regression
variable {I J : Type} [Fintype J] (X : I → J → ℝ)
def fitted (b : J → ℝ) (i : I) := ∑ j, X i j * b j

def step (b v : J → ℝ) (s : ℝ) := fun j => b j + s * v j

theorem along (b v : J → ℝ) (s : ℝ) (i : I) :
    fitted X (step b v s) i = fitted X b i + s * fitted X v i := by
  simp only [fitted,step,mul_add,mul_left_comm _ s,sum_add_distrib,← mul_sum]

theorem subtract (a b : J → ℝ) (i : I) :
    fitted X (a-b) i = fitted X a i - fitted X b i := by
  simp [fitted,mul_sub,sum_sub_distrib]

variable [Fintype I] (D : Cell I)
def loss (b : J → ℝ) :=
  ∑ i, D.flag true i * (D.change i - fitted X b i)^2

def Optimal (b : J → ℝ) := ∀ c, loss X D b ≤ loss X D c

def Null (v : J → ℝ) := ∀ i, D.flag true i ≠ 0 → fitted X v i = 0

variable {X D} {a b v : J → ℝ}

theorem trainingSame (z : Null X D v) (b : J → ℝ) (s : ℝ) :
    loss X D (step b v s) = loss X D b := by
  apply sum_congr rfl
  intro i _
  by_cases h : D.flag true i = 0
  · simp [h]
  simp [along,z i h]

theorem optimalAlong (h : Optimal X D b) (z : Null X D v) (s : ℝ) :
    Optimal X D (step b v s) := fun c => by rw [trainingSame z]; exact h c

theorem midpoint (X : I → J → ℝ) (D : Cell I) (a b : J → ℝ) :
    (∑ i, D.flag true i * (fitted X (a-b) i)^2) =
      2 * loss X D a + 2 * loss X D b - 4 * loss X D (step b (a-b) (1/2)) := by
  simp only [loss,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [along,subtract]; ring

theorem uniqueOnTraining (h : Optimal X D a) (k : Optimal X D b) :
    Null X D (a-b) := by
  let m := step b (a-b) (1/2)
  have pos (i : I) (_ : i ∈ univ) : 0 ≤ D.flag true i * (fitted X (a-b) i)^2 :=
    mul_nonneg (by unfold Cell.flag; split <;> norm_num) (sq_nonneg _)
  have eq : (∑ i, D.flag true i * (fitted X (a-b) i)^2) = 0 := by
    refine le_antisymm ?_ (sum_nonneg pos)
    rw [midpoint]
    linarith [h m,k m]
  intro i hi
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg pos).mp eq i (mem_univ i))).resolve_left hi)

end Regression

end
end CausalEconometrics.Spatial
