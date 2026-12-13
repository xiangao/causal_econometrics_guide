import ProfileInference.BCFScale
import ProfileInference.BARTSweep

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

namespace Scale

def unit : BART.Noise := ⟨1,1,by norm_num,by norm_num⟩

theorem unitBase : unit.base = 1 := by simp [unit,BART.Noise.base]

theorem conditionalLaw (k : ℕ) (S : ℝ) :
    unit.conditional k S = gammaMeasure ((1+k)/2) ((1+S)/2) := by
  rw [BART.Noise.conditional,unitBase]
  rfl

/-- S is the squared norm of leaf values divided by their base SD.
At fixed leaves the data likelihood does not involve the multiplier. -/
def joint (k : ℕ) (S : ℝ) (f : ℝ → ℝ) :=
  ∫ d, d ^ ((k : ℝ)/2) * (BART.Noise.kernel S d * f d) ∂gammaMeasure (1/2) (1/2)

theorem leafTilt (k : ℕ) {S : ℝ} (hs : 0 ≤ S) (f : ℝ → ℝ) :
    joint k S f = unit.multiplier k * unit.factor k S *
      ∫ d, f d ∂gammaMeasure ((1+k)/2) ((1+S)/2) := by
  have h := unit.absorb k (fun d => BART.Noise.kernel S d * f d)
  rw [unit.tilt k hs,conditionalLaw,← mul_assoc (unit.multiplier k)] at h
  rw [unitBase] at h
  exact h

theorem fullConditional (k : ℕ) {S : ℝ} (hs : 0 ≤ S) (f : ℝ → ℝ) :
    joint k S f / joint k S (fun _ => 1) =
      ∫ d, f d ∂gammaMeasure ((1+k)/2) ((1+S)/2) := by
  have := isProbabilityMeasure_gammaMeasure (by positivity : 0 < (1+(k:ℝ))/2)
    (by positivity : 0 < (1+S)/2)
  have hp : 0 < unit.factor k S := by
    unfold BART.Noise.factor
    rw [unitBase]
    positivity
  rw [leafTilt k hs,leafTilt k hs,integral_const,probReal_univ,one_smul,mul_one,
    mul_div_cancel_left₀ _ (mul_pos (unit.multiplierPos k) hp).ne']

theorem correctedDraw (k : ℕ) {S : ℝ} (hs : 0 ≤ S) (f : ℝ → ℝ) :
    (∫ g, f (g / ((1+S)/2)) ∂gammaMeasure ((1+k)/2) 1) =
      joint k S f / joint k S (fun _ => 1) := by
  have h := unit.chiDraw k (r := 1) zero_le_one (fun g => f (g / ((1+S)/2)))
  have e := unit.chiDraw k hs f
  rw [unitBase,conditionalLaw,show (1+1)/2 = (1 : ℝ) by norm_num] at h
  rw [unitBase,conditionalLaw] at e
  rw [fullConditional k hs,← h,← e]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  have : 0 < 1 + S := by positivity
  field_simp
  ring

end Scale

end
end CausalEconometrics.BCF
