import ProfileInference.PanelOracle

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

namespace TwoTypes

abbrev Chance := Set.Icc (0:ℝ) 1

def coin (p : Chance) : Measure Bool :=
  ENNReal.ofReal p.val • Measure.dirac true +
    ENNReal.ofReal (1-p.val) • Measure.dirac false

instance (p : Chance) : IsProbabilityMeasure (coin p) where
  measure_univ := by
    simp only [coin,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2)]
    simp

def indicator (a : Bool) : ℝ := if a then 1 else 0

theorem coinMean (p : Chance) : ∫ a, indicator a ∂coin p = p.val := by
  unfold coin
  rw [integral_add_measure,integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal p.property.1]
  · simp [indicator]
  · exact (integrable_dirac (by finiteness)).smul_measure
      ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by finiteness)).smul_measure
      ENNReal.ofReal_ne_top

abbrev paths (p : Chance) := Measure.pi (fun _ : Time => coin p)
def draw (j : Time) (w : Time → Bool) := indicator (w j)

theorem independent (p : Chance) : Assignment (paths p) draw p.val := by
  have m : Measurable indicator := Measurable.of_discrete
  refine ⟨fun j => m.comp (measurable_pi_apply j),?_,?_,?_⟩
  · intro j w; unfold draw indicator; split <;> simp
  · intro j
    have law := measurePreserving_eval (fun _ : Time => coin p) j
    rw [← coinMean p,← law.map_eq,integral_map law.measurable.aemeasurable m.aestronglyMeasurable]
    rfl
  have h := iIndepFun_pi (μ := fun _ : Time => coin p)
    (X := fun _ => indicator) (fun _ => m.aemeasurable)
  exact fun _ _ ne => h.indepFun ne

def low : Chance := ⟨1/2,by norm_num⟩
def high : Chance := ⟨1/5,by norm_num⟩

/-- The covariate, intercept and effect equal the type, which is
constant within the firm. The two types are equally likely. -/
def outcome (a : ℝ) := response draw (fun _ => 2*a) (fun _ => a) (fun _ _ => 0)

def numerator (i : Time) (a : ℝ) (p : Chance) :=
  ∫ w, dm draw i w * dm (outcome a) i w ∂paths p

def denominator (i : Time) (p : Chance) :=
  ∫ w, (dm draw i w)^2 ∂paths p

theorem weighted (i : Time) (a : ℝ) (p : Chance) :
    numerator i a p = varianceAt 5 p.val * a := by
  have h := (independent p).outcome (fun _ => 2*a) (fun _ => a) (fun _ _ => 0)
    i (by decide) (fun _ => by simp) (fun _ => by simp)
  have e : localSlope (fun _ : Time => a) i = a := by
    simp [localSlope,within,bar]
  rw [e] at h
  exact h

theorem differentTargets (i : Time) :
    let β := (numerator i 0 low + numerator i 1 high) /
      (denominator i low + denominator i high)
    β = 16/41 ∧ β < ((0:ℝ)+1)/2 := by
  have eq (p) : denominator i p = varianceAt 5 p.val := (independent p).dmSquare i
  dsimp only
  rw [weighted,weighted,eq,eq]
  norm_num [varianceAt,low,high]

end TwoTypes

end
end CausalEconometrics.Panel
