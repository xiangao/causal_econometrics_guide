import ProfileInference.QMLBinary

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Binary

def signal (x : ℝ) := (gaussianPDFReal 1 1 x + gaussianPDFReal (-1) 1 x)/2

theorem signalPos (x : ℝ) : 0 < signal x :=
  half_pos (add_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
    (gaussianPDFReal_pos _ _ _ one_ne_zero))

theorem oracleBound (x : ℝ) : -1 < oracle x ∧ oracle x < 1 := by
  have hp := gaussianPDFReal_pos 1 1 x one_ne_zero
  have hn := gaussianPDFReal_pos (-1) 1 x one_ne_zero
  rw [oracle,lt_div_iff₀ (add_pos hp hn),div_lt_iff₀ (add_pos hp hn)]
  constructor <;> linarith

theorem oracleScore (x : ℝ) :
    x + deriv (fun y => Real.log (signal y)) x = oracle x := by
  let p := fun _ : Bool => (1/2 : ℝ)
  let a := fun b : Bool => if b then (1:ℝ) else -1
  have h : marginal p a 1 = signal := by
    ext y
    simp [marginal,p,a,signal]
    ring
  have e := tweedie p a (v := 1) one_ne_zero x (h.symm ▸ signalPos x)
  rw [h] at e
  rw [show x + deriv (fun y => Real.log (signal y)) x =
    numerator p a 1 x / signal x by simpa using e]
  have hden := add_pos (gaussianPDFReal_pos 1 1 x one_ne_zero)
    (gaussianPDFReal_pos (-1) 1 x one_ne_zero)
  rw [oracle,div_eq_div_iff (signalPos x).ne' hden.ne']
  simp [numerator,p,a,signal]
  ring

theorem regret (g : ℝ → ℝ) (x : ℝ) :
    loss g x - loss oracle x = signal x * (g x - oracle x)^2 := by
  have hp := gaussianPDFReal_pos 1 1 x one_ne_zero
  have hn := gaussianPDFReal_pos (-1) 1 x one_ne_zero
  have := add_pos hp hn
  unfold loss term oracle signal
  field_simp
  ring

theorem oracleCont : Continuous oracle := by
  have h : ∀ x, gaussianPDFReal 1 1 x + gaussianPDFReal (-1) 1 x ≠ 0 :=
    fun x => (add_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (gaussianPDFReal_pos _ _ _ one_ne_zero)).ne'
  have c (m : ℝ) : Continuous (gaussianPDFReal m 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  exact ((c 1).sub (c (-1))).div ((c 1).add (c (-1))) h

theorem lossCont {g : ℝ → ℝ} (hc : Continuous g) : Continuous (loss g) := by
  unfold loss term gaussianPDFReal
  fun_prop

theorem lossPos (x : ℝ) : 0 < loss oracle x := by
  have hp := gaussianPDFReal_pos 1 1 x one_ne_zero
  have hn := gaussianPDFReal_pos (-1) 1 x one_ne_zero
  exact half_pos (add_pos_of_pos_of_nonneg
    (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr (oracleBound x).2.ne)))
    (mul_nonneg hn.le (sq_nonneg _)))

theorem oracleInt : Integrable (loss oracle) := by
  apply (affineInt 0 0).mono_nonneg (lossCont oracleCont).aestronglyMeasurable
    (ae_of_all _ fun x => (lossPos x).le)
  exact ae_of_all _ fun x => sub_nonneg.mp (by
    rw [regret]
    exact mul_nonneg (signalPos x).le (sq_nonneg _))

theorem oracleRiskPos : 0 < risk oracle :=
  integral_pos_of_integrable_nonneg_ne_zero (lossCont oracleCont)
    oracleInt (fun x => (lossPos x).le) (lossPos 0).ne'

theorem oracleOptimal (g : ℝ → ℝ) (hg : Integrable (loss g)) :
    risk oracle ≤ risk g := by
  apply integral_mono oracleInt hg
  intro x
  exact sub_nonneg.mp (by rw [regret]; exact mul_nonneg (signalPos x).le (sq_nonneg _))

theorem strictRisk : risk oracle < 1/2 := by
  let g := affine (1/2) 0
  have hp : 0 < loss g 3 - loss oracle 3 := by
    rw [regret]
    apply mul_pos (signalPos _)
    apply sq_pos_of_ne_zero
    unfold g affine
    linarith [(oracleBound 3).2]
  have h := integral_pos_of_integrable_nonneg_ne_zero
    (f := fun x => loss g x - loss oracle x)
    ((lossCont (by unfold g affine; fun_prop)).sub (lossCont oracleCont))
    ((affineInt _ _).sub oracleInt)
    (fun x => by change 0 ≤ loss g x - loss oracle x; rw [regret]; exact mul_nonneg (signalPos x).le (sq_nonneg _)) hp.ne'
  rw [integral_sub (affineInt _ _) oracleInt] at h
  change 0 < risk (affine (1/2) 0) - risk oracle at h
  rw [affineRisk] at h
  linarith

end Binary

end
end CausalEconometrics.EventQML
