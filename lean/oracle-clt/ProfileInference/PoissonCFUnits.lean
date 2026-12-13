import ProfileInference.PoissonCFWithin
import ProfileInference.KernelFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Dose RichIV
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

def units (id : I → K) : Space I where
  carrier := {y | ∃ a : K → ℝ, ∀ i, y i = a (id i)}
  zero_mem' := ⟨fun _ => 0,fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a+b,fun i => by simp [h,k]⟩
  smul_mem' := by
    rintro c x ⟨a,h⟩
    exact ⟨c • a,fun i => by simp [h]⟩

def average (id : I → K) (x : Vec I) (k : K) :=
  (∑ i with id i = k, x i) / (univ.filter fun i => id i = k).card

def repeatMean (id : I → K) (x : Vec I) : Vec I :=
  WithLp.toLp 2 fun i => average id x (id i)

omit [Fintype K] in
theorem deviations (id : I → K) (x : Vec I) (k : K) :
    ∑ i with id i = k, (x i - average id x k) = 0 := by
  let s := univ.filter fun i => id i = k
  by_cases h : s = ∅
  · change ∑ i ∈ s, _ = _
    rw [h,sum_empty]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,average]
  change (∑ i ∈ s, x i) - (s.card : ℝ) * ((∑ i ∈ s, x i)/s.card) = 0
  rw [mul_div_cancel₀ _ (by positivity),sub_self]

theorem projection (id : I → K) (x : Vec I) :
    (units id).starProjection x = repeatMean id x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (show repeatMean id x ∈ units id from ⟨average id x,fun _ => rfl⟩)
  rintro y ⟨a,h⟩
  rw [PiLp.inner_apply,← sum_fiberwise univ id]
  refine sum_eq_zero fun k _ => ?_
  have e : ∀ i ∈ univ.filter (fun i => id i = k),
      inner ℝ ((x-repeatMean id x) i) (y i) = a k * (x i-average id x k) := by
    intro i hi
    simp [repeatMean,h,(mem_filter.mp hi).2]
  rw [sum_congr rfl e,← mul_sum,deviations,mul_zero]

theorem averages (id : I → K) (S : Space I) :
    mundlak (units id) S = S ⊔ Submodule.span ℝ (repeatMean id '' (S : Set (Vec I))) := by
  have eq : repeatMean id = (units id).starProjection := funext fun x => (projection id x).symm
  rw [eq,mundlak]
  congr 1
  exact (Submodule.span_eq (S.map (units id).starProjection.toLinearMap)).symm

end
end CausalEconometrics.PoissonCF
