import ProfileInference.OOBPair

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

structure Series (μ : Measure Z) where
  one : ∀ _n i : ℕ, Rule μ i
  two : ∀ _n i _j : ℕ, Rule μ i
  omitOther : ∀ n i j, j ∉ (two n i j).train

namespace Series
variable (A : Series μ)

def cost (P : Measure Ω) (U : ℕ → Ω → Z) (n i j : ℕ) :=
  if i = j then risk P ((A.one n i).eval U)
  else risk P ((A.one n i).eval U - (A.two n i j).eval U)

def budget (P : Measure Ω) (U : ℕ → Ω → Z) (n : ℕ) :=
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, A.cost P U n i j) / n

def bias (P : Measure Ω) (U : ℕ → Ω → Z) (n : ℕ) :=
  Real.sqrt n * scoreMean n (fun i => ∫ t, |(A.one n i).drift U t| ∂P)

def fluct (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => (A.one n i).noise U t)

structure Moments (P : Measure Ω) (U : ℕ → Ω → Z) : Prop where
  single : ∀ n i, MemLp ((A.one n i).eval U) 2 P
  deleted : ∀ n i j, MemLp ((A.two n i j).eval U) 2 P

variable {A}
theorem pair (s : Sample P μ U) (m : A.Moments P U) (n i j : ℕ) :
    (∫ t, (A.one n i).noise U t * (A.one n j).noise U t ∂P) ≤
      (A.cost P U n i j + A.cost P U n j i)/2 := by
  by_cases ne : i = j
  · subst j
    simpa only [cost,ite_true,← sq,add_self_div_two] using
      (show (∫ t, (A.one n i).noise U t ^ 2 ∂P) ≤ risk P ((A.one n i).eval U)
        from (A.one n i).noiseRisk s (m.single n i))
  simp only [cost,ne,Ne.symm ne,ite_false]
  exact (A.one n i).pairBound s ne _ _ _ (A.omitOther n i j) (A.omitOther n j i)
    (m.single n i) (m.single n j) (m.deleted n i j) (m.deleted n j i)

theorem momentBound (s : Sample P μ U) (m : A.Moments P U) (n : ℕ) :
    Integrable (fun t => (A.fluct U n t)^2) P ∧
    risk P (A.fluct U n) ≤ A.budget P U n := by
  let V := fun i => (A.one n i).noise U
  let l := Finset.range n
  have lp (i) : MemLp (V i) 2 P := (A.one n i).noiseLp s (m.single n i)
  have ij (i j) : Integrable (fun t => V i t * V j t) P :=
    (lp i).integrable_mul (lp j)
  have row (i) := integrable_finsetSum l (fun j _ => ij i j)
  have mat := integrable_finsetSum l (fun i _ => row i)
  have eq (t) : (A.fluct U n t)^2 = (∑ i ∈ l, ∑ j ∈ l, V i t * V j t)/n := by
    change (Real.sqrt n * ((∑ i ∈ l, V i t) / n))^2 = _
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow,sq (∑ i ∈ l, V i t)]
    simp only [Finset.sum_mul,Finset.mul_sum]
    by_cases h : n = 0
    · simp [h]
    field_simp
    rw [Finset.sum_comm]
  unfold risk
  simp_rw [eq]
  refine ⟨mat.div_const _,?_⟩
  rw [integral_div,integral_finsetSum l (fun i _ => row i)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ l, ∑ j ∈ l, (A.cost P U n i j + A.cost P U n j i)/2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum l (fun j _ => ij i j)]
      exact Finset.sum_le_sum (fun j _ => pair s m n i j)
    _ = _ := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => A.cost P U n j i)]
      exact add_self_div_two _

end Series

end
end CausalEconometrics.BLP.OOB
