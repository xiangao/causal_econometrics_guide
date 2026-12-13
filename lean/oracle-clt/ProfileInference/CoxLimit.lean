import ProfileInference.CoxUniform

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

def observed (D : Design Z J) (f : ℝ → (J → ℝ) → ℝ) (a : Z) :=
  if D.event a then f (D.y a) (D.x a) else 0

def oracle (D : Design Z J) (P : Measure Z) (b : J → ℝ) (t : ℝ) (x : J → ℝ) :=
  lin x b - log (D.risk P b t)

def value (D : Design Z J) (P : Measure Z) (b : J → ℝ) :=
  ∫ a, D.observed (D.oracle P b) a ∂P

theorem logBound {a b k : ℝ} (p : 0 < k) (i : k ≤ a) (j : k ≤ b) :
    |log a - log b| ≤ |a-b|/k := by
  have u {x y : ℝ} (l : k ≤ x) (m : k ≤ y) : log x-log y ≤ |x-y|/k := by
    have hx := p.trans_le l
    have hy := p.trans_le m
    rw [← log_div hx.ne' hy.ne']
    apply (log_le_sub_one_of_pos (div_pos hx hy)).trans
    rw [show x/y-1 = (x-y)/y by rw [sub_div,div_self hy.ne']]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) p m)
  exact abs_sub_le_iff.mpr ⟨u i j,by rw [abs_sub_comm];exact u j i⟩

namespace Regular
variable (h : D.Regular P τ)
include h

omit [IsProbabilityMeasure P] in
theorem obsMeas (b : J → ℝ) : Measurable (D.observed (D.oracle P b)) :=
  Measurable.ite h.eventSet ((h.linMeas b).sub ((h.anti b).measurable.comp h.my).log) measurable_const

theorem obsInt (b : J → ℝ) : Integrable (D.observed (D.oracle P b)) P := by
  let L := |log (D.risk P b 0)| + |log (D.risk P b τ)|
  apply ((h.first.mul_const (dist b 0)).add (integrable_const L)).mono'
    (h.obsMeas b).aestronglyMeasurable
  filter_upwards with a
  simp only [observed,Pi.add_apply,Real.norm_eq_abs,oracle]
  split
  · apply (abs_sub _ _).trans
    refine add_le_add ?_ ?_
    · simpa [lin] using lip (D.x a) 0 b
    have q := h.lastPos b
    have l := h.anti b (h.time a).2
    have x := log_le_log q l
    have y := log_le_log (q.trans_le l) (h.anti b (h.time a).1)
    unfold L
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log (D.risk P b 0)),neg_le_abs (log (D.risk P b τ)),
      abs_nonneg (log (D.risk P b τ)),abs_nonneg (log (D.risk P b 0))]
  unfold L size
  rw [abs_zero]
  positivity

end Regular
end Design

end
end CausalEconometrics.Cox
