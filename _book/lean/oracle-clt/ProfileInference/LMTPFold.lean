import ProfileInference.LMTPCap
import ProfileInference.HoldoutPolicy

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

def oracleRow (z : Record) := (policy true z).row - (policy false z).row

theorem oracleWald {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Record} (s : Sample P population U) (q : ℝ) (hq : 0 ≤ q) :
    WaldLimits P (Holdout.mean U oracleRow) (Holdout.se U oracleRow)
      1 (Real.sqrt benchmark) q := by
  have eq : oracleRow = fun z => oracle z + 1 := by
    funext z; exact (sub_eq_iff_eq_add.mp (policyInfluence z))
  have m : Measurable oracleRow := by rw [eq]; fun_prop
  have lp : MemLp oracleRow 2 population := by
    rw [eq]; exact oracleLp.add (memLp_const _)
  have mean : ∫ z, oracleRow z ∂population = 1 := by
    rw [eq,integral_add (oracleLp.integrable (by norm_num)) (integrable_const _),oracleMean]
    simp
  have v : Var[oracleRow; population] = benchmark := by
    rw [variance_eq_integral m.aemeasurable,mean,eq,← oracleVariance,
      variance_eq_integral oracleMeas.aemeasurable,oracleMean]
    simp
  have h := Holdout.meanWald s oracleRow m lp (v.symm ▸ variancePositive) q hq
  rwa [mean,v] at h

/-- An intercept update solves a weighted residual equation on the
training fold. Post-update clipping changes that equation. -/
def trainingSum (I : Finset ℕ) (w y p : ℕ → ℝ) := ∑ i ∈ I, w i * (y i - p i)

theorem afterClipping (I : Finset ℕ) (w y p clipped : ℕ → ℝ) :
    |trainingSum I w y clipped| ≤ |trainingSum I w y p| +
      ∑ i ∈ I, |w i| * |p i - clipped i| := by
  have h : trainingSum I w y clipped =
      trainingSum I w y p + ∑ i ∈ I, w i * (p i - clipped i) := by
    unfold trainingSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => w i*(p i-clipped i)) I

def training (n : ℕ) (role : ℕ → Bool) (b : Bool) :=
  (Finset.range n).filter (fun i => role i = b)

theorem twoFolds (n : ℕ) (role : ℕ → Bool) (f : ℕ → Fit) :
    scoreMean n (fun i => (f i).targeting) =
    ((∑ i ∈ training n role true, (f i).targeting) +
      (∑ i ∈ training n role false, (f i).targeting)) / (n:ℝ) := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.range n)
    (fun i => role i = true) (fun i => (f i).targeting)
  simp only [Bool.not_eq_true] at h
  rw [scoreMean,training,training,h]

end
end CausalEconometrics.LMTP
