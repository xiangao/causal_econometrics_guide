import ProfileInference.IRMLearner
import ProfileInference.ForestSlice

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IRM
open ATT Influence CrossFit
noncomputable section
variable {X Z Ω K : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {δ : ℝ} {H : Population X μ δ} {J : Treated H} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}

open Forest

def logOdds (w : Profile) :=
  -0.4 + 0.2*w.2.1 + 0.15*w.2.2.1 + 0.2*w.2.2.2 + 0.15*w.2.1*w.2.2.2

def assignment (w : Profile) := prob (Real.exp (logOdds w))

/-- A conservative two-sided bound on the entire support of npcausal2. -/
theorem designOverlap (w : Profile) (b : w.2.1 ∈ Set.Icc (0:ℝ) 1)
    (u : w.2.2.1 ∈ Set.Icc (0:ℝ) 4) (v : w.2.2.2 ∈ Set.Icc (0:ℝ) 5) :
    assignment w ∈ Set.Icc (0.02:ℝ) (1-0.02) := by
  obtain ⟨bl,bh⟩ := b
  obtain ⟨ul,uh⟩ := u
  obtain ⟨vl,vh⟩ := v
  have lo : -0.4 ≤ logOdds w := by unfold logOdds; nlinarith
  have hi : logOdds w ≤ (1+1)+0.5 := by unfold logOdds; nlinarith
  have half : Real.exp 0.5 ≤ 2 := by
    have h := Real.add_one_le_exp (-(0.5:ℝ))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have one : Real.exp 1 ≤ 4 := by
    rw [show (1:ℝ) = 0.5+0.5 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 0.5]
  have two : Real.exp (1+1) ≤ 16 := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have up : Real.exp (logOdds w) ≤ 32 := by
    apply (Real.exp_le_exp.mpr hi).trans
    rw [Real.exp_add]
    exact (mul_le_mul two half (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  unfold assignment prob
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [Real.add_one_le_exp (logOdds w)]),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem gridAssignment (i j : ℕ) : assignment (point i j) = propensity i j := by
  simp only [point,assignment,propensity,logOdds,index,mul_one]

theorem gridMargin {i j : ℕ} (hi : i ≤ 256) (hj : j ≤ 256) :
    propensity i j ∈ Set.Icc (0.02:ℝ) (1-0.02) := by
  have hi' : (i : ℝ) ≤ 256 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 256 := by exact_mod_cast hj
  rw [← gridAssignment]
  apply designOverlap
  · norm_num [point]
  · exact ⟨by simp only [point,coord]; positivity, by simp only [point,coord]; linarith⟩
  · exact ⟨by simp only [point,coord]; positivity, by simp only [point,coord]; linarith⟩

theorem gapAfterClip {ε p q : ℝ} (h : δ ≤ 1-δ)
    (margin : p ∈ Set.Icc (2*δ) (1-2*δ)) (gap : ε ≤ |q-p|) :
    min ε δ ≤ |truncate δ q - p| := by
  obtain ⟨lo,hi⟩ := margin
  rcases le_total q δ with a|a
  · rw [truncate,min_eq_left (a.trans h),max_eq_left a]
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (δ-p)])
  rcases le_total q (1-δ) with b|b
  · rw [unchanged (show q ∈ Set.Icc δ (1-δ) from ⟨a,b⟩)]
    exact (min_le_left _ _).trans gap
  rw [truncate,min_eq_right b,max_eq_right h]
  exact (min_le_right _ _).trans (by linarith [le_abs_self (1-δ-p)])

/-- X can be restricted to the rounded support. Only the selected interior
profiles need a specified mass and propensity. -/
structure Slice (H : Population X μ δ) where
  features : X → Profile
  atom : ℕ → ℕ → X
  point : ∀ i j, i ≤ 256 → j ≤ 256 → features (atom i j) = Forest.point i j
  truth : ∀ i j, i ≤ 256 → j ≤ 256 → H.p (atom i j) = assignment (features (atom i j))
  mass : ∀ i j, i ≤ 256 → j ≤ 256 → μ.real {z | H.x z = atom i j} = 1/80000000

omit [IsProbabilityMeasure μ] in
theorem clippedGap (S : Slice H) (cut : δ ≤ 0.01) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : Ranger, ∃ i j : ℕ, i ≤ 256 ∧ j ≤ 256 ∧
      ε ≤ |truncate δ (R.predict (S.features (S.atom i j))) - H.p (S.atom i j)| := by
  obtain ⟨ε,pos,gap⟩ := uniformGap
  refine ⟨min ε δ,lt_min pos H.pos,?_⟩
  intro R
  obtain ⟨F,e⟩ := R.slice
  obtain ⟨i,j,hi,hj,d⟩ := gap F
  refine ⟨i,j,hi,hj,?_⟩
  rw [S.truth i j hi hj,S.point i j hi hj,gridAssignment,e]
  obtain ⟨lo,up⟩ := gridMargin hi hj
  exact gapAfterClip (by linarith) ⟨by linarith,by linarith⟩ d

end
end CausalEconometrics.IRM
