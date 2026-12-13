import ProfileInference.BARTTree

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {I : Type} (m : ℕ) (offset : ℝ) (old fresh : ℕ → I → ℝ)

/-- Before component k is updated, all earlier components have the
new values. All remaining components retain their previous draws. -/
def hybrid (k : ℕ) (i : I) := offset +
  ∑ j ∈ Finset.range m, if j < k then fresh j i else old j i

def other (k : ℕ) (i : I) := offset +
  ∑ j ∈ (Finset.range m).erase k, if j < k then fresh j i else old j i

theorem start (i : I) :
    hybrid m offset old fresh 0 i = offset + ∑ j ∈ Finset.range m, old j i := by
  simp [hybrid]

theorem finish (i : I) :
    hybrid m offset old fresh m i = offset + ∑ j ∈ Finset.range m, fresh j i := by
  unfold hybrid
  congr 1
  exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)

theorem removeOld {k : ℕ} (h : k < m) (i : I) :
    hybrid m offset old fresh k i - old k i = other m offset old fresh k i := by
  unfold hybrid other
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr h)]
  simp [← add_assoc]

theorem addNew {k : ℕ} (h : k < m) (i : I) :
    other m offset old fresh k i + fresh k i = hybrid m offset old fresh (k+1) i := by
  unfold hybrid other
  have e : (∑ j ∈ (Finset.range m).erase k, if j < k then fresh j i else old j i) =
      ∑ j ∈ (Finset.range m).erase k, if j < k+1 then fresh j i else old j i := by
    apply Finset.sum_congr rfl
    intro j hj
    have := (Finset.mem_erase.mp hj).1
    simp only [show j < k+1 ↔ j < k by omega]
  rw [e,← Finset.sum_erase_add (Finset.range m)
    (fun j => if j < k+1 then fresh j i else old j i) (Finset.mem_range.mpr h)]
  simp [add_assoc]

theorem replaySweep (f : ℕ → I → ℝ)
    (init : ∀ i, f 0 i = offset + ∑ j ∈ Finset.range m, old j i)
    (step : ∀ k < m, ∀ i, f (k+1) i = f k i - old k i + fresh k i) :
    ∀ k ≤ m, ∀ i, f k i = hybrid m offset old fresh k i := by
  intro k
  induction k with
  | zero => intro _ i; rw [init,start]
  | succ j ih =>
    intro h i
    have hj : j < m := h
    rw [step _ hj,ih hj.le,removeOld _ _ _ _ hj,addNew _ _ _ _ hj]

def residual (y : I → ℝ) (k : ℕ) (i : I) :=
  y i - (hybrid m offset old fresh k i - old k i)

theorem fullLikelihood [Fintype I] (D : Data I) (y : I → ℝ) {k : ℕ} (h : k < m)
    (e : D.r = residual m offset old fresh y k) (candidate : I → ℝ) :
    D.kernel candidate = ∏ i, Real.exp (-(D.w i) *
      (y i - (other m offset old fresh k i + candidate i))^2/2) := by
  unfold Data.kernel
  simp only [e,residual,removeOld _ _ _ _ h,sub_add_eq_sub_sub]

end
end CausalEconometrics.BART
