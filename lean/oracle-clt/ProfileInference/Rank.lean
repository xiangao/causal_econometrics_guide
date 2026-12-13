import ProfileInference.Order

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {B : ℕ}

/-- Reference law of a reflected estimation error and B centered refits. -/
def reference (B : ℕ) (μ : Measure ℝ) :=
  μ.prod (Measure.pi (fun _ : Fin B => μ))

instance referenceProb (B : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (reference B μ) := by unfold reference; infer_instance

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem noTie (f : (Fin B → ℝ) → ℝ) (hf : Measurable f) :
    reference B μ {z | z.1 = f z.2} = 0 := by
  have me : MeasurableSet {z : ℝ × (Fin B → ℝ) | z.1 = f z.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [reference,Measure.prod_apply_symm me]
  have eq (x : Fin B → ℝ) :
      (fun t => (t,x)) ⁻¹' {z : ℝ × (Fin B → ℝ) | z.1 = f z.2} = {f x} := rfl
  simp_rw [eq,measure_singleton]
  simp

omit [NullSingletonClass μ] in
theorem splitCoord (i : Fin (B+1)) :
    MeasurePreserving (fun x : Fin (B+1) → ℝ => (x i, x ∘ i.succAbove))
      (Measure.pi fun _ => μ) (reference B μ) :=
  measurePreserving_piFinSuccAbove (α := fun _ : Fin (B+1) => ℝ) (fun _ => μ) i

theorem distinct :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (B+1) => μ), Function.Injective x := by
  have h : ∀ᵐ x ∂Measure.pi (fun _ : Fin (B+1) => μ),
      ∀ i : Fin (B+1), ∀ j : Fin B, x i ≠ x (i.succAbove j) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    let E := {z : ℝ × (Fin B → ℝ) | z.1 = z.2 j}
    have me : MeasurableSet E :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    have eq := (splitCoord μ i).measure_preimage me.nullMeasurableSet
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact eq.trans (noTie μ (fun x : Fin B → ℝ => x j) (measurable_pi_apply _))
  filter_upwards [h] with x hx
  intro i j e
  by_contra ne
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact hx j k e.symm

private theorem equalEventCount {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (S : Fin (B+1) → Set Ω) (k : Fin B) (p : ℝ)
    (ms : ∀ i, MeasurableSet (S i)) (same : ∀ i, ν.real (S i) = p)
    (count : ∀ᵐ x ∂ν, ∑ i, (S i).indicator (fun _ => (1:ℝ)) x = k.val + 1) :
    p = (k.val + 1 : ℝ)/(B+1) := by
  have total : (∫ x, ∑ i, (S i).indicator (fun _ => (1:ℝ)) x ∂ν) = (k.val + 1 : ℝ) := by
    rw [integral_congr_ae (g := fun _ => (k.val+1:ℝ)) count]
    simp
  rw [integral_finsetSum (f := fun i => (S i).indicator (fun _ => (1:ℝ))) _
    (fun i _ => (integrable_const (1:ℝ)).indicator (ms i))] at total
  have each (i) : (∫ x, (S i).indicator (fun _ => (1:ℝ)) x ∂ν) = p :=
    (integral_indicator_one (ms i)).trans (same i)
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at total
  exact (eq_div_iff (by positivity : (B:ℝ)+1 ≠ 0)).mpr ((mul_comm _ _).trans total)

/-- Under an atomless iid reference law the threshold falls below
order statistic k+1 with probability (k+1)/(B+1). -/
theorem rankProbability (k : Fin B) :
    (reference B μ).real {z | z.1 < order k z.2} = (k.val + 1 : ℝ) / (B+1) := by
  let ν := Measure.pi (fun _ : Fin (B+1) => μ)
  let E := {z : ℝ × (Fin B → ℝ) | z.1 < order k z.2}
  let S := fun i : Fin (B+1) => (fun x : Fin (B+1) → ℝ => (x i, x ∘ i.succAbove)) ⁻¹' E
  have me : MeasurableSet E := measurableSet_lt measurable_fst
    ((continuousOrder k).measurable.comp measurable_snd)
  have ms (i) : MeasurableSet (S i) := (splitCoord μ i).measurable me
  have same (i) : ν.real (S i) = (reference B μ).real E := (splitCoord μ i).measureReal_preimage me.nullMeasurableSet
  apply equalEventCount ν S k _ ms same
  filter_upwards [distinct (B := B) μ] with x hx
  rw [← leaveSum x hx k]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i < order k (x ∘ i.succAbove)
  · rw [Set.indicator_of_mem (show x ∈ S i from h),ite_eq_left h]
  · rw [Set.indicator_of_notMem (show x ∉ S i from h),ite_eq_right h]

def miss (μ : Measure ℝ) (i j : Fin B) (r : ℝ) :=
  (reference B μ).real {z | z.1 < blend i j r z.2}

theorem missBounds {i j : Fin B} {r : ℝ} (ij : i ≤ j) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    miss μ i j r ∈ Set.Icc ((i.val + 1 : ℝ)/(B+1)) ((j.val + 1 : ℝ)/(B+1)) := by
  rw [← rankProbability μ i,← rankProbability μ j]
  exact ⟨measureReal_mono fun z h => lt_of_lt_of_le h (blendBounds ij hr z.2).1,
    measureReal_mono fun z h => lt_of_lt_of_le h (blendBounds ij hr z.2).2⟩

end
end CausalEconometrics.Bootstrap
