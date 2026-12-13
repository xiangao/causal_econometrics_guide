import CausalEconometricsLean.TerzaLaw

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

open PoissonIV

def mills (t : ℝ) := gaussianPDFReal 0 1 t / Φ t
def offset (d : Bool) (x r : ℝ) := log (h d x r)
def residual (d : Bool) (x : ℝ) := side d (mills (side d x))
def slope (d : Bool) (x r : ℝ) := r + residual d (x+r)

theorem index (d : Bool) (x r : ℝ) :
    offset d x r = r^2/2 + log (prob d (x+r)) - log (prob d x) := by
  rw [offset,h,log_mul (exp_pos _).ne' (div_pos (positive _ _) (positive _ _)).ne',
    log_exp,log_div (positive _ _).ne' (positive _ _).ne']
  ring

theorem normalize (d : Bool) (x : ℝ) : offset d x 0 = 0 := by simp [index]

theorem untreated (x : ℝ) :
    residual false x = -gaussianPDFReal 0 1 x / (1-Φ x) := by
  have t : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by simp [gaussianPDFReal_def]
  change -(gaussianPDFReal 0 1 (-x) / prob false x) = _
  rw [t,lower,neg_div]

theorem logProb (d : Bool) (x : ℝ) :
    HasDerivAt (fun t => log (prob d t)) (residual d x) x := by
  have e := (standardNormalCDFDerivative (side d x)).log (standardNormalScore _).2.2.ne'
  cases d
  · have k := e.comp x (hasDerivAt_id x).neg
    simpa [side,Function.comp_def,residual,mills,prob,Φ] using k
  · exact e

theorem gradient (d : Bool) (x r : ℝ) : HasDerivAt (offset d x) (slope d x r) r := by
  have e := (logProb d (x+r)).comp r ((hasDerivAt_id r).const_add x)
  have a := (((hasDerivAt_id r).pow 2).div_const 2).add e
  rw [show offset d x = fun t => t^2/2 + log (prob d (x+t)) - log (prob d x)
    from funext (index d x)]
  simpa [slope,Function.comp_def] using a.sub_const (log (prob d x))

theorem expansion (d : Bool) (x r s : ℝ) :
    offset d x r - offset d x s - slope d x s*(r-s) =
      offset d (x+s) (r-s) - residual d (x+s)*(r-s) := by
  rw [index,index,index,slope,show x+s+(r-s) = x+r by ring]
  ring

theorem boundZero (d : Bool) (x r : ℝ) (hr : r ≠ 0) :
    0 < offset d x r - residual d x*r ∧ offset d x r - residual d x*r < r^2/2 := by
  rw [index]
  cases d
  · simpa [prob,side,neg_add,add_comm (-r) (-x),mills,residual,Φ] using
      terzaNormalRemainder (-x) (-r) (neg_ne_zero.mpr hr)
  · exact terzaNormalRemainder x r hr

theorem envelope (d : Bool) (x r s : ℝ) :
    let e := offset d x r - offset d x s - slope d x s*(r-s)
    0 ≤ e ∧ e ≤ (r-s)^2/2 := by
  dsimp only
  rw [expansion]
  by_cases h : r = s
  · simp [h,normalize]
  · obtain ⟨lo,hi⟩ := boundZero d (x+s) _ (sub_ne_zero.mpr h)
    exact ⟨lo.le,hi.le⟩

end
end CausalEconometrics.Terza
