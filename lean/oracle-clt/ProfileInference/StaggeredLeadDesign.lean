import ProfileInference.StaggeredFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

structure Schedule (I T G J : Type) extends Design I T G J where
  base : G → T
  prior : ∀ g, ¬ active g (base g)

namespace Schedule
open Classical
variable {I T G J : Type} (D : Schedule I T G J)

def Lead (g : G) (s : T) := ¬ D.active g s ∧ s ≠ D.base g

abbrev Coeff (I T G J : Type) :=
  (I → ℝ) × (T → ℝ) × (G → T → ℝ) × (G → T → J → ℝ)

variable [Fintype J]

/-- For the pre-only design the entire post row is zero. Unused parameter
coordinates are harmless, including the lead at the reference date. -/
def row (all : Bool) (p : Coeff I T G J) (i : I) (t : T) : ℝ :=
  let c := p.1 i + p.2.1 t
  match D.group i with
  | none => c
  | some g =>
    if D.active g t then
      if all then c + ∑ j, D.x i t j * p.2.2.2 g t j else 0
    else c + if t = D.base g then 0 else p.2.2.1 g t

def reg (all : Bool) : Coeff I T G J →ₗ[ℝ] (I × T → ℝ) where
  toFun p it := D.row all p it.1 it.2
  map_add' p q := by
    funext ⟨i,t⟩
    cases h : D.group i with
    | none => simp [row,h]; ring
    | some g =>
      by_cases a : D.active g t
      · cases all <;> simp [row,h,a,mul_add,sum_add_distrib]
        ring
      · by_cases b : t = D.base g <;> simp [row,h,a,b,D.prior] <;> ring
  map_smul' c p := by
    funext ⟨i,t⟩
    cases h : D.group i with
    | none => simp [row,h]; ring
    | some g =>
      by_cases a : D.active g t
      · cases all <;> simp [row,h,a,mul_add,mul_sum,mul_left_comm]
      · by_cases b : t = D.base g <;> simp [row,h,a,b,D.prior] <;> ring

variable (all : Bool) (p : Coeff I T G J) {i : I} {g : G}

theorem never (hi : D.group i = none) (t : T) :
    D.reg all p (i,t) = p.1 i + p.2.1 t := by simp [reg,row,hi]

theorem reference (hi : D.group i = some g) :
    D.reg all p (i,D.base g) = p.1 i + p.2.1 (D.base g) := by
  simp [reg,row,hi,D.prior]

theorem before (hi : D.group i = some g) {t : T} (h : D.Lead g t) :
    D.reg all p (i,t) = p.1 i + p.2.1 t + p.2.2.1 g t := by
  simp [reg,row,hi,h.1,h.2]

theorem after (hi : D.group i = some g) {t : T} (h : D.active g t) :
    D.reg true p (i,t) = p.1 i + p.2.1 t + ∑ j, D.x i t j * p.2.2.2 g t j := by
  simp [reg,row,hi,h]

def post (it : I × T) := ∃ g, D.group it.1 = some g ∧ D.active g it.2

theorem masked (it : I × T) :
    D.reg false p it = if D.post it then 0 else D.reg true p it := by
  rcases it with ⟨i,t⟩
  cases e : D.group i with
  | none => simp [post,reg,row,e]
  | some g => by_cases a : D.active g t <;> simp [post,reg,row,e,a]

variable [Fintype I] [Fintype T]

def preLoss (y : I × T → ℝ) (q : Coeff I T G J) :=
  ∑ it ∈ univ.filter (fun it => ¬ D.post it), (y it - D.reg true q it)^2

theorem splitLoss (y : I × T → ℝ) :
    loss (D.reg false) y p = D.preLoss y p + ∑ it ∈ univ.filter D.post, (y it)^2 := by
  unfold loss preLoss
  rw [add_comm, ← sum_filter_add_sum_filter_not univ D.post]
  congr 1
  · exact sum_congr rfl (fun it h => by rw [D.masked, ite_eq_left (mem_filter.mp h).2, sub_zero])
  · exact sum_congr rfl (fun it h => by rw [D.masked, ite_eq_right (mem_filter.mp h).2])

theorem preBest (y : I × T → ℝ) :
    Best (D.reg false) y p ↔ ∀ q, D.preLoss y p ≤ D.preLoss y q := by
  simp only [Best, D.splitLoss, add_le_add_iff_right]

def estimate (g : G) (s : T) : (I × T → ℝ) →ₗ[ℝ] ℝ where
  toFun y := (ols (D.reg all) y).2.2.1 g s
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

end Schedule

end
end CausalEconometrics.Staggered
