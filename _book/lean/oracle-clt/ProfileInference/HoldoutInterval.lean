import ProfileInference.HoldoutGroup

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

/-- Any training-defined score and measurable bin. Its evaluation
share is random even if the training share equals one fifth. -/
def bin (a : X → ℝ) (ma : Measurable a) (B : Set ℝ) (mb : MeasurableSet B) : Rule X where
  take := (a ⁻¹' B).indicator (fun _ => (1:ℝ))
  meas := measurable_const.indicator (ma mb)
  binary u := by by_cases h : u ∈ a ⁻¹' B <;> simp [h]

variable (A B : Rule X) (E : Evaluation μ x)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [MeasurableSpace Ω] in
theorem realizedCount (n : ℕ) (t : Ω) : A.reported E U n t =
    (∑ i ∈ Finset.range n, A.take (x (U i t))*E.score (U i t)) /
    (∑ i ∈ Finset.range n, A.take (x (U i t))) := by
  unfold Rule.reported estimate share scoreMean observations Rule.numerator Rule.members
  by_cases hn : n = 0
  · simp [hn]
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

theorem groupInterval (s : Sample P μ U) (pos : 0 < A.mass μ x) :
    Gates.Inference P μ (A.row E) (A.reported E U) (A.rows E U) (A.target E) :=
  Gates.inference s (A.expansion E s pos)

def gap (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) := A.reported E U n t - B.reported E U n t

def gapRows (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) := A.rows E U n i t - B.rows E U n i t

theorem rankingInterval (s : Sample P μ U) (pa : 0 < A.mass μ x) (pb : 0 < B.mass μ x) :
    TendstoInMeasure P (fun n t => scoreCov n (fun i => A.rows E U n i t)
      (fun i => B.rows E U n i t)) atTop (fun _ => cov[A.row E,B.row E; μ]) ∧
    Gates.Inference P μ (fun z => A.row E z - B.row E z)
      (gap A B E U) (gapRows A B E U) (A.target E - B.target E) := by
  have a := A.expansion E s pa
  have b := B.expansion E s pb
  exact ⟨a.covLimit s b,Gates.inference s (a.difference s b)⟩

theorem disjointCov (pa : 0 < A.mass μ x) (pb : 0 < B.mass μ x)
    (disjoint : ∀ u, A.take u = 0 ∨ B.take u = 0) : cov[A.row E,B.row E; μ] = 0 := by
  have lp (D : Rule X) : MemLp (D.row E) 2 μ := by
    unfold Rule.row
    simp only [div_eq_mul_inv]
    exact (D.centeredLp E).mul_const _
  have zero (z) : (A.row E * B.row E) z = 0 := by
    rcases disjoint (x z) with e|e <;> simp [Rule.row,Rule.centeredRow,Rule.numerator,e]
  rw [covariance_eq_sub (lp A) (lp B)]
  simp only [zero,integral_zero]
  simp [Rule.row,integral_div,A.zero E pa,B.zero E pb]

theorem disjointVar (pa : 0 < A.mass μ x) (pb : 0 < B.mass μ x)
    (disjoint : ∀ u, A.take u = 0 ∨ B.take u = 0) :
    Var[fun z => A.row E z - B.row E z; μ] = Var[A.row E; μ] + Var[B.row E; μ] := by
  have lp (D : Rule X) : MemLp (D.row E) 2 μ := by
    unfold Rule.row
    simp only [div_eq_mul_inv]
    exact (D.centeredLp E).mul_const _
  rw [variance_fun_sub (lp A) (lp B),disjointCov A B E pa pb disjoint,mul_zero,sub_zero]

end
end CausalEconometrics.Holdout
