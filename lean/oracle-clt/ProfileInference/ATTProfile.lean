import ProfileInference.ATTFolds

/-! Chapter 8, equation 4. Pointwise bounds for a held-out observation.
The outcome prediction f can take any real value. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section

def numerator (a y p m : ℝ) := (a - (1-a)*p/(1-p))*(y-m)

def change (a y p m q f : ℝ) := numerator a y q f - numerator a y p m

def meanWeight (m q f : ℝ) := (m-f)/(1-q)

def oddsError (p q : ℝ) := (p-q)/((1-q)*(1-p))

def outcomeWeight (m q u v : ℝ) := (1-2*m)*v^2 - 2*(q*(u*v))

theorem changeFormula (a y p m q f : ℝ) (hp : 0 < 1-p) (hq : 0 < 1-q) :
    change a y p m q f = (a-q)*meanWeight m q f + (1-a)*(y-m)*oddsError p q := by
  unfold change numerator meanWeight oddsError
  field_simp
  ring

/-- The last two terms integrate to zero under the propensity and control
mean moment conditions. The outcome may be any number in [0,1]. -/
theorem squareEnvelope (a y p m q u v : ℝ) (ha : a = 0 ∨ a = 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ((a-q)*u + (1-a)*(y-m)*v)^2 ≤
      u^2 + (1-p)*v^2/4 + (a-p)*(-(1/4)*v^2) +
        (1-a)*(y-m)*outcomeWeight m q u v := by
  have ht : 0 ≤ (1-a)*v^2 := mul_nonneg (by rcases ha with e|e <;> simp [e]) (sq_nonneg _)
  have hq' : (a-q)^2 ≤ 1 := by
    rcases ha with e|e <;> rw [e] <;> nlinarith [hq.1,hq.2]
  have part : (a-q)^2*u^2 ≤ u^2 := mul_le_of_le_one_left (sq_nonneg _) hq'
  have slack := mul_nonneg ht (add_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
    (sq_nonneg (m-1/2)))
  unfold outcomeWeight
  rcases ha with e|e <;> subst a <;> linarith only [part,slack]

theorem probabilityGap {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    |p-q| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hp.2,hq.1],by linarith [hp.1,hq.2]⟩

theorem weightBound {δ d x : ℝ} (pos : 0 < δ) (le : δ ≤ d) :
    |x / d| ≤ δ⁻¹ * |x| := by
  rw [abs_div,abs_of_pos (pos.trans_le le),div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ pos le) (abs_nonneg _)

theorem overlapEnvelope {δ p q : ℝ} (m f : ℝ) (pos : 0 < δ) (hp : δ ≤ 1-p) (hq : δ ≤ 1-q) :
    meanWeight m q f ^ 2 + (1-p)*oddsError p q ^ 2/4 ≤
      (m-f)^2/δ^2 + (p-q)^2/(4*δ^3) := by
  have sp := pos.trans_le hp
  have sq' := pos.trans_le hq
  have sqle := pow_le_pow_left₀ pos.le hq 2
  have cube : δ^3 ≤ (1-q)^2*(1-p) := by
    rw [pow_succ]
    exact mul_le_mul sqle hp pos.le (sq_nonneg _)
  unfold meanWeight oddsError
  rw [div_pow,show (1-p)*((p-q)/((1-q)*(1-p)))^2/4 =
    (p-q)^2/(4*((1-q)^2*(1-p))) by field_simp]
  exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) sqle)
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr))

end
end CausalEconometrics.ATT
