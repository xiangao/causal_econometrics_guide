import ProfileInference.BartikVariance
import ProfileInference.SynthRank

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]
open Synthetic.Assignment

def signed (r : Vec K) (b : K → Bool) : Vec K :=
  WithLp.toLp 2 fun k => if b k then r k else -r k

def signP [DecidableEq K] (U : Space L) (s : K → Vec L) (r : Vec K) (y x : Vec L) (t : ℝ) :=
  p (fun b => score U s (signed r b) (y-t • x))

variable (U : Space L) (s : K → Vec L) (r : Vec K)
  (u : Vec L) (x c : (K → Bool) → Vec L) (β : ℝ)

theorem atTruth [DecidableEq K] (hc : ∀ b, c b ∈ U) (b : K → Bool) :
    signP U s r (c b + β • x b + u) (x b) β b =
      p (fun a => score U s (signed r a) u) b := by
  have h (a : K → Bool) : score U s (signed r a) (c b + β • x b + u - β • x b) =
      score U s (signed r a) u := by
    rw [collapse,adjusted,structural U s _ _ (hc b),add_sub_cancel_left,collapse]
  simp only [signP,h]

/-- Conditional on fixed magnitudes and independent fair signs. -/
theorem signSize [DecidableEq K] (hc : ∀ b, c b ∈ U) {α : ℝ} (ha : 0 ≤ α) :
    ((univ.filter fun b => signP U s r (c b + β • x b + u) (x b) β b ≤ α).card : ℝ) /
      2^(Fintype.card K) ≤ α := by
  have h := size (fun a => score U s (signed r a) u) α ha
  simp only [atTruth U s r u x c β hc]
  simpa only [reject,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using h

theorem signValue (k : K) (b : K → Bool) : |signed r b k| = |r k| := by
  change |if b k then r k else -r k| = _
  split <;> simp

/-- If only one shock has nonzero loading, the absolute randomization
statistic is constant and the normal comparison also never rejects at z≥1. -/
theorem one (w : Vec K) (j : K) (h : ∀ k, k ≠ j → w k = 0) (g : Vec K) :
    |⟪w,g⟫| = |w j| * |g j| ∧ ⟪w,g⟫^2 = meat w g := by
  have e : ⟪w,g⟫ = w j * g j := by
    rw [PiLp.inner_apply,sum_eq_single j]
    · rw [Real.inner_apply,mul_comm]
    · intro i _ hi; simp [h i hi]
    · simp
  rw [e,abs_mul,meat,sum_eq_single j,mul_pow]
  · exact ⟨rfl,rfl⟩
  · intro i _ hi; simp [h i hi]
  · simp

theorem uninformative [DecidableEq K] (j : K)
    (h : ∀ k, k ≠ j → loading U s u k = 0) (b : K → Bool) :
    p (fun a => score U s (signed r a) u) b = 1 := by
  have eq (a : K → Bool) : |score U s (signed r a) u| = |loading U s u j| * |r j| := by
    rw [collapse,(one _ j h _).1,signValue]
  unfold p Synthetic.Assignment.tail
  simp [eq]

end
end CausalEconometrics.Bartik
