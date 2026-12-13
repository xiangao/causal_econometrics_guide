import ProfileInference.SpatialFitted

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

open MeasureTheory ProbabilityTheory

/- A draw is a whole block. Neighbors inside the block can share
arbitrary shocks and determine one another's exposure. -/
variable {I B : Type} [Fintype B] [DecidableEq I]

def block (s : B → I) (i : I) :=
  (∑ j, if s j = i then (1 : ℝ) else 0) / Fintype.card B

theorem blockBounds [Nonempty B] (s : B → I) (i : I) :
    0 ≤ block s i ∧ block s i ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  rw [block,div_le_one (by positivity)]
  exact (sum_le_sum (g := fun _ => (1 : ℝ))
    (fun j (_ : j ∈ univ) => by split <;> norm_num)).trans (by simp)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def empirical (obs : ℕ → Ω → B → I) (ω : Ω) (n : ℕ) (i : I) :=
  (∑ l ∈ range n, block (obs l ω) i) / n

omit [MeasurableSpace Ω] in
theorem empiricalMoment [Fintype I] (obs : ℕ → Ω → B → I) (ω : Ω)
    (n : ℕ) (x : I → ℝ) :
    moment (empirical obs ω n) x =
      ((∑ l ∈ range n, ∑ j, x (obs l ω j)) / Fintype.card B) / n := by
  simp only [moment,empirical,block,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  congr 2
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  simp [ite_mul]

variable [Fintype I] [Nonempty B] [MeasurableSpace I] [MeasurableSingletonClass I]
    {obs : ℕ → Ω → B → I}

theorem blockLaw (m : Measurable (obs 0)) (ind : iIndepFun obs P)
    (same : ∀ n, IdentDistrib (obs n) (obs 0) P P) :
    ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => empirical obs ω n i) atTop
      (𝓝 (∫ ω, block (obs 0 ω) i ∂P)) := by
  apply ae_all_iff.mpr
  intro i
  let f : (B → I) → ℝ := fun s => block s i
  have mf : Measurable f := by
    unfold f block
    fun_prop
  have ig : Integrable (f ∘ obs 0) P := by
    refine (integrable_const (1 : ℝ)).mono ((mf.comp m).aestronglyMeasurable) ?_
    filter_upwards with ω
    have b := blockBounds (obs 0 ω) i
    simpa only [Function.comp_apply,f,Real.norm_eq_abs,abs_of_nonneg b.1,abs_one] using b.2
  exact strong_law_ae_real (fun n => f ∘ obs n) ig
    (fun _ _ ne => (ind.indepFun ne).comp mf mf) (fun n => (same n).comp mf)

variable {Z K : Type} [Fintype Z] [DecidableEq Z] [Fintype K] [DecidableEq K]
  {D : Cell I} {p : I → ℝ} {z : I → Z} {U : Potential I} {later : I → K}
  {F : Z → Fit} {f : ℕ → Ω → Z → Fit}

theorem blockConsistency (m : Measurable (obs 0)) (ind : iIndepFun obs P)
    (same : ∀ n, IdentDistrib (obs n) (obs 0) P P)
    (pop : ∀ i, p i = ∫ ω, block (obs 0 ω) i ∂P)
    (h : D.Identified p z U later) (mass : total p ≠ 0)
    (v : ∀ k, (F k).Valid) (ok : ∀ k, D.Correct (part p z k) (F k))
    (conv : ∀ᵐ ω ∂P, ∀ k, Fit.Converges (fun n => f n ω k) (F k)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => avg (empirical obs ω n) (D.score z (f n ω)))
      atTop (𝓝 (D.target p z U)) := by
  filter_upwards [blockLaw m ind same,conv] with ω law fits
  apply Cell.consistent h _ fits v ok mass
  intro i
  rw [pop]
  exact law i

end
end CausalEconometrics.Spatial
