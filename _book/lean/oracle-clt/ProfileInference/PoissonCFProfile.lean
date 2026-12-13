import ProfileInference.PoissonCFUnits
import ProfileInference.CountFamily

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Dose RichIV NonlinearDID
variable {I K Θ : Type} [Fintype I]

def indices (U : Space I) (x v : Vec I) (r : ℝ) : Set (Vec I) :=
  {y | ∃ a ∈ U, y = x + r • v + a}

theorem attainable (U : Space I) (x v w : Vec I) (r : ℝ) :
    indices U x v r = indices U x w r ↔ r • (v-w) ∈ U := by
  constructor
  · intro h
    have hi : x + r • v ∈ indices U x w r :=
      h ▸ (show x + r • v ∈ indices U x v r from ⟨0,U.zero_mem,(add_zero _).symm⟩)
    obtain ⟨a,ha,e⟩ := hi
    rw [smul_sub,show r • v - r • w = a by
      have t := add_left_cancel (e.trans (add_assoc _ _ _))
      rw [t]; abel]
    exact ha
  · intro h
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨r • (v-w)+a,U.add_mem h ha,by rw [smul_sub]; abel⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a-r • (v-w),U.sub_mem ha h,by rw [smul_sub]; abel⟩

def loss (y z : Vec I) := ∑ i, poisson.loss (y i) (z i)

def values (U : Space I) (y v : Vec I) (x : Θ → Vec I) (r : Θ → ℝ) (θ : Θ) :=
  loss y '' indices U (x θ) v (r θ)

def solves (L : Θ → Set ℝ) (θ : Θ) :=
  ∃ t ∈ L θ, ∀ b, ∀ w ∈ L b, t ≤ w


theorem objective (id : I → K) (S U : Space I) (sub : units id ≤ U)
    (y d : Vec I) (x : Θ → Vec I) (r : Θ → ℝ) :
    values U y (orth (mundlak (units id) S) d) x r =
      values U y (orth (units id ⊔ S) d) x r := by
  funext θ
  unfold values
  rw [(attainable U _ _ _ _).mpr (U.smul_mem _ (sub (actual (units id) S d)))]

theorem sameFit (id : I → K) (S U : Space I) (sub : units id ≤ U)
    (y d : Vec I) (x : Θ → Vec I) (r : Θ → ℝ) (θ : Θ) :
    solves (values U y (orth (mundlak (units id) S) d) x r) θ ↔
      solves (values U y (orth (units id ⊔ S) d) x r) θ := by
  rw [objective id S U sub]

end
end CausalEconometrics.PoissonCF
