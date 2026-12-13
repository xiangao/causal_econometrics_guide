import ProfileInference.BartikDesign

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

variable (U : Space L) (s : K → Vec L) (V : Space K)

def Linked := ∀ v ∈ V, instrument s v ∈ U

theorem scoreZero {v : Vec K} (h : instrument s v ∈ U) (y : Vec L) :
    score U s v y = 0 := by
  rw [score,move]
  exact (U.mem_orthogonal _).mp (orthMem U y) _ h

/-- A shock control disappears from every regional moment exactly when
its exposure belongs to the regional control space. -/
theorem linkedIff : Linked U s V ↔ ∀ y, loading U s y ∈ Vᗮ := by
  constructor
  · intro h y
    apply (V.mem_orthogonal' _).mpr
    intro v hv
    rw [← collapse]
    exact scoreZero U s (h v hv) y
  · intro h v hv
    have e := (V.mem_orthogonal' _).mp (h (orth U (instrument s v))) v hv
    rw [← collapse,score,inner_self_eq_zero,orth,sub_eq_zero] at e
    rw [e]
    exact U.starProjection_apply_mem _

theorem centered (link : Linked U s V) (g : Vec K) (y : Vec L) :
    score U s (orth V g) y = score U s g y := by
  rw [collapse,collapse,orth,inner_sub_right,
    (V.mem_orthogonal' _).mp ((linkedIff U s V).mp link y) _ (V.starProjection_apply_mem _),
    sub_zero]

def scaleBy (m : K → ℝ) (v : Vec K) : Vec K :=
  WithLp.toLp 2 fun k => Real.sqrt (m k) * v k

def cell (m : K → ℝ) (y : Vec L) : Vec K :=
  WithLp.toLp 2 fun k => loading U s y k / m k

def supported (m : K → ℝ) := ∀ k, 0 ≤ m k ∧ (m k = 0 → s k = 0)

variable {m : K → ℝ}

theorem preserves (mass : supported s m) (g : Vec K) (y : Vec L) :
    ⟪scaleBy m g,scaleBy m (cell U s m y)⟫ = score U s g y := by
  rw [collapse,PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.inner_apply,Real.inner_apply]
  rw [mul_comm ((scaleBy m g) k),mul_comm ((loading U s y) k)]
  change (Real.sqrt (m k) * (loading U s y k / m k)) *
    (Real.sqrt (m k) * g k) = g k * loading U s y k
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (mass k).1]
  by_cases h : m k = 0
  · simp [loading,(mass k).2 h,h]
  field_simp

/-- Regress normalized shock means with weights m. A zero-mass column
is harmless if its regional exposure vector is zero. -/
theorem weighted (mass : supported s m)
    (link : ∀ v ∈ V, ∃ q, v = scaleBy m q ∧ instrument s q ∈ U)
    (g : Vec K) (y : Vec L) :
    ⟪orth V (scaleBy m g),scaleBy m (cell U s m y)⟫ = score U s g y := by
  rw [orth,inner_sub_left,preserves U s mass]
  obtain ⟨q,e,h⟩ := link _ (V.starProjection_apply_mem (scaleBy m g))
  rw [e,preserves U s mass,scoreZero U s h,sub_zero]

theorem sameFit (mass : supported s m)
    (link : ∀ v ∈ V, ∃ q, v = scaleBy m q ∧ instrument s q ∈ U)
    (g : Vec K) (y x : Vec L) (rel : score U s g x ≠ 0) (b : ℝ) :
    Second U (instrument s g) x y b ↔
      Second V (scaleBy m g) (scaleBy m (cell U s m x)) (scaleBy m (cell U s m y)) b := by
  have h := weighted U s V mass link g
  rw [fwl U _ _ _ rel,fwl V _ _ _ (by rw [h]; exact rel),h,h]
  rfl

end
end CausalEconometrics.Bartik
