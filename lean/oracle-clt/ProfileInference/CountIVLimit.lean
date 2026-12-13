import ProfileInference.CountIVFit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

open Influence

variable {K : Type} [Fintype K] (w a b : K → ℝ)

/-- Dependence between instruments and between the two parts is allowed. -/
theorem consistent (A B : ℕ → K → ℝ) (t : ℝ)
    (pos : 0 < mass w b) (moment : ∀ j, a j + exp (-t)*b j = 0)
    (ha : ∀ j, Tendsto (fun n => A n j) atTop (𝓝 (a j)))
    (hb : ∀ j, Tendsto (fun n => B n j) atTop (𝓝 (b j))) :
    (∀ᶠ n in atTop, 0 < mass w (B n) ∧ 0 < root w (A n) (B n)) ∧
    Tendsto (fun n => -log (root w (A n) (B n))) atTop (𝓝 t) := by
  have m : Tendsto (fun n => mass w (B n)) atTop (𝓝 (mass w b)) :=
    tendsto_finsetSum _ fun j _ => ((hb j).pow 2).const_mul (w j)
  have c : Tendsto (fun n => crossTerm w (A n) (B n)) atTop (𝓝 (crossTerm w a b)) :=
    tendsto_finsetSum _ fun j _ => ((ha j).const_mul (w j)).mul (hb j)
  have q : Tendsto (fun n => root w (A n) (B n)) atTop (𝓝 (root w a b)) :=
    c.neg.div m pos.ne'
  rw [identify w a b pos t moment] at q
  refine ⟨(m.eventually (lt_mem_nhds pos)).and (q.eventually (lt_mem_nhds (exp_pos _))),?_⟩
  simpa using (q.log (exp_pos _).ne').neg

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def average (X : K → ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) (j : K) :=
  scoreMean n (fun i => X j i ω)

structure Rows (P : Measure Ω) (X : K → ℕ → Ω → ℝ) (a : K → ℝ) : Prop where
  int : ∀ j, Integrable (X j 0) P
  indep : ∀ j, iIndepFun (X j) P
  ident : ∀ j i, IdentDistrib (X j i) (X j 0) P P
  mean : ∀ j, (∫ ω, X j 0 ω ∂P) = a j

omit [IsProbabilityMeasure P] in
theorem means {X : K → ℕ → Ω → ℝ} (h : Rows P X a) :
    ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => average X ω n j) atTop (𝓝 (a j)) := by
  apply ae_all_iff.mpr
  intro j
  rw [← h.mean j]
  exact strong_law_ae_real (X j) (h.int j)
    (fun _ _ hi => (h.indep j).indepFun hi) (h.ident j)

omit [IsProbabilityMeasure P] in
theorem sample {X Y : K → ℕ → Ω → ℝ} (t : ℝ) (pos : 0 < mass w b)
    (moment : ∀ j, a j + exp (-t)*b j = 0) (hx : Rows P X a) (hy : Rows P Y b) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, 0 < mass w (average Y ω n) ∧
      0 < root w (average X ω n) (average Y ω n)) ∧
      Tendsto (fun n => -log (root w (average X ω n) (average Y ω n))) atTop (𝓝 t) := by
  filter_upwards [means a hx,means b hy] with ω u v
  exact consistent w a b _ _ t pos moment u v

end
end CausalEconometrics.CountIV
