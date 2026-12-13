import ProfileInference.RichIVProjection
import ProfileInference.KernelFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

/-- Coordinates of the regional variables can include square roots of
regional regression weights. Controls must be scaled in the same way. -/
def instrument (s : K → Vec L) (g : Vec K) : Vec L := ∑ k, g k • s k

def loading (U : Space L) (s : K → Vec L) (u : Vec L) : Vec K :=
  WithLp.toLp 2 (fun k => ⟪s k,orth U u⟫)

def score (U : Space L) (s : K → Vec L) (g : Vec K) (u : Vec L) :=
  ⟪orth U (instrument s g),u⟫

variable (U : Space L) (s : K → Vec L) (g : Vec K)

theorem move (z y : Vec L) : ⟪orth U z,y⟫ = ⟪z,orth U y⟫ := by
  rw [orth,orth,inner_sub_left,inner_sub_right,Submodule.inner_starProjection_left_eq_right]

theorem collapse (u : Vec L) : score U s g u = ⟪loading U s u,g⟫ := by
  rw [score,move,instrument,sum_inner,PiLp.inner_apply]
  exact sum_congr rfl fun k _ => by rw [real_inner_smul_left,Real.inner_apply,mul_comm]; rfl

theorem loadingEntry (u : Vec L) (k : K) :
    loading U s u k = ⟪orth U (s k),u⟫ := (move U _ _).symm

theorem asSum (u : Vec L) : score U s g u = ∑ k, g k * ⟪orth U (s k),u⟫ := by
  rw [collapse,PiLp.inner_apply]
  exact sum_congr rfl fun k _ => by rw [Real.inner_apply,loadingEntry,mul_comm]

theorem slope (x y : Vec L) (relevant : score U s g x ≠ 0) (b : ℝ) :
    Second U (instrument s g) x y b ↔
    b = ⟪loading U s y,g⟫ / ⟪loading U s x,g⟫ := by
  rw [← collapse,← collapse]
  exact fwl _ _ _ _ relevant _

theorem adjusted (y x : Vec L) (t : ℝ) :
    loading U s (y-t • x) = loading U s y - t • loading U s x := by
  ext k
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,loadingEntry,
    inner_sub_right,real_inner_smul_right]

theorem structural (x u : Vec L) {c : Vec L} (hc : c ∈ U) (β : ℝ) :
    loading U s (c + β • x + u) = β • loading U s x + loading U s u := by
  ext k
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,loadingEntry,
    inner_add_right,real_inner_smul_right]
  rw [(U.mem_orthogonal' _).mp (orthMem U _) c hc,zero_add]

theorem error (x u : Vec L) {c : Vec L} (hc : c ∈ U) (β : ℝ) :
    score U s g (c + β • x + u) = β * score U s g x + score U s g u := by
  rw [collapse,structural U s x u hc,inner_add_left,real_inner_smul_left,collapse,collapse]

theorem discrepancy (x u : Vec L) {c : Vec L} (hc : c ∈ U) (β : ℝ)
    (rel : score U s g x ≠ 0) :
    score U s g (c + β • x + u) / score U s g x - β =
    score U s g u / score U s g x := by
  rw [error _ _ _ _ _ hc,add_div,mul_div_cancel_right₀ _ rel,add_sub_cancel_left]

end
end CausalEconometrics.Bartik
