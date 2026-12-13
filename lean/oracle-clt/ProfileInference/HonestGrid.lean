import ProfileInference.HonestCoverage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

/-- The interval between the smallest and largest accepted points.
An empty acceptance grid covers nothing. -/
def gridCovers (G : Set ℝ) (x r θ : ℝ) :=
  ∃ l ∈ G, ∃ u ∈ G, l ≤ θ ∧ θ ≤ u ∧ |x-l| ≤ r ∧ |x-u| ≤ r

theorem gridInside {G : Set ℝ} {x r θ : ℝ} (h : gridCovers G x r θ) : |x-θ| ≤ r := by
  obtain ⟨l,_,u,_,hl,hu,a,b⟩ := h
  rw [abs_le] at a b ⊢
  constructor <;> linarith

/-- At an interior parameter, only the adjacent grid points matter. -/
structure Bracket (G : Set ℝ) (θ l u : ℝ) : Prop where
  left : l ∈ G
  right : u ∈ G
  lower : l ≤ θ
  upper : θ ≤ u
  below : ∀ z ∈ G, z ≤ θ → z ≤ l
  above : ∀ z ∈ G, θ ≤ z → u ≤ z

variable {G : Set ℝ} {θ l u x r d : ℝ}

theorem Bracket.iff (h : Bracket G θ l u) :
    gridCovers G x r θ ↔ u-r ≤ x ∧ x ≤ l+r := by
  constructor
  · rintro ⟨i,hi,j,hj,a,b,p,q⟩
    rw [abs_le] at p q
    constructor <;> linarith [h.below i hi a,h.above j hj b]
  · rintro ⟨a,b⟩
    refine ⟨l,h.left,u,h.right,h.lower,h.upper,?_,?_⟩ <;> rw [abs_le] <;>
      constructor <;> linarith [h.lower,h.upper]

theorem Bracket.pad (h : Bracket G θ l u) (hl : θ-l ≤ d) (hu : u-θ ≤ d)
    (ok : |x-θ| ≤ r) : gridCovers G x (r+d) θ := by
  rw [h.iff]
  rw [abs_le] at ok
  constructor <;> linarith

theorem beyondGrid (h : ∀ v ∈ G, v < θ) : ¬gridCovers G x r θ := by
  rintro ⟨_,_,j,hj,_,he,_⟩
  exact (h j hj).not_ge he

/-- Standardized center at a midpoint in the no-curvature case. -/
theorem midpoint (h : Bracket G 0 (-d) d) (c : ℝ) :
    {z | gridCovers G z c 0} = band (c-d) 0 := by
  ext z
  simp only [Set.mem_ofPred_eq,h.iff,band,Set.mem_Icc]
  constructor <;> intro e <;> constructor <;> linarith

theorem gridLoss (h : Bracket G 0 (-d) d) (hd : 0 < d) {c a k L : ℝ} (dc : d ≤ c)
    (s : Sizes a k) (hl : tail L = k/2) (hc : calibrated a k 0 L c) :
    normal.real {z | gridCovers G z c 0} < 1-a := by
  rw [midpoint h,bandMass (sub_nonneg.mpr dc),add_zero,sub_zero]
  linarith [exactSize s hl hc,strictTail (sub_lt_self c hd)]

theorem simulatedLoss {c a k L : ℝ} (s : Sizes a k) (hl : k/2 < tail L)
    (hc : calibrated a k 0 L c) (pos : 0 ≤ c) :
    normal.real (band c 0) < 1-a := by
  rw [bandMass pos,add_zero,sub_zero]
  rw [calibrated,neg_zero,half] at hc
  have u : 0 < 1-adjusted a k := by linarith [s.bounds.2,s.small]
  linarith [mul_lt_mul_of_pos_left hl u, s.adjustedEq]

end
end CausalEconometrics.Honest
