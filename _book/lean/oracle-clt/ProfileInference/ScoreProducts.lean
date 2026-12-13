import ProfileInference.ScoreSample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

open EventQML
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Vec I} {D : Design (Vec J) I T}

def pair (x : Vec I) (ij : I × I) := x ij.1 * x ij.2
def products (U : ℕ → Ω → Vec I) (n : ℕ) := pair ∘ U n

structure Panel (P : Measure Ω) (U : ℕ → Ω → Vec I) : Prop where
  meas : ∀ i, Measurable (U i)
  ind : iIndepFun U P
  law : ∀ i, IdentDistrib (U i) (U 0) P P
  fourth : ∀ i, MemLp (fun ω => U 0 ω i) 4 P

theorem Panel.sample (s : Panel P U) :
    Sample P (products U) (Function.uncurry (population P (U 0))) := by
  have h : Measurable (pair (I := I)) := by unfold pair; fun_prop
  have hp : MemLp (products U 0) 2 P := by
    have : ENNReal.HolderTriple 4 4 2 := by
      constructor
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    exact memLp_pi_iff.mpr fun i => (s.fourth i.1).mul (s.fourth i.2)
  refine ⟨fun i => h.comp (s.meas i),s.ind.comp (fun _ => pair) (fun _ => h),
    fun i => (s.law i).comp h,hp,?_⟩
  ext ij
  let A : Vec (I × I) →L[ℝ] ℝ := ContinuousLinearMap.proj ij
  exact (A.integral_comp_comm (hp.integrable (by norm_num))).symm

omit [Fintype I] [MeasurableSpace Ω] in
theorem empiricalProducts (U : ℕ → Ω → Vec I) (ω : Ω) (n : ℕ) :
    Function.curry (avg (products U) n ω) = empirical U ω n := by
  ext i j
  simp [avg,products,pair,Finset.sum_apply,empirical,div_eq_inv_mul]

end
end CausalEconometrics.QMLInference
