import ProfileInference.HonestHybrid

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

variable {a k c L A b μ : ℝ}

/-- Bound a tail after shifting a Gaussian location inside the null band. -/
theorem oneSide (hA : 0 ≤ A) (hc : 0 ≤ c)
    (size : tail c ≤ a * tail (-A)) (hμ : μ ≤ A) :
    tail (A+c-μ) ≤ a * tail (-μ) := by
  have h := tailRatio (show -A ≤ c by linarith) (sub_nonneg.mpr hμ)
  rw [show c+(A-μ) = A+c-μ by ring, show -A+(A-μ) = -μ by ring] at h
  apply le_of_mul_le_mul_right _ (tailPos (-A))
  exact h.trans ((mul_le_mul_of_nonneg_right size (tailNonneg (-μ))).trans_eq (by ring))

def band (r μ : ℝ) := Set.Icc (-r-μ) (r-μ)

theorem bandMass {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) :
    normal.real (band r μ) = 1 - tail (r+μ) - tail (r-μ) := by
  rw [band,mass (by linarith),show -(-r-μ) = r+μ by ring]

theorem coverShift (h : Sizes a k) (hb : 0 ≤ b) (hle : b ≤ A)
    (hL : tail L ≤ k/2) (hc : calibrated a k b L c) (hμ : |μ| ≤ A) :
    1-a ≤ normal.real (band (A+c) μ) := by
  have cp := (criticalBounds h hb hL hc).1
  have t := criticalSize h hb hL hc hle
  have f {m : ℝ} := oneSide (μ := m) (hb.trans hle) cp t
  have u := f (abs_le.mp hμ).2
  have v := f (show -μ ≤ A by linarith [(abs_le.mp hμ).1])
  rw [neg_neg,sub_neg_eq_add] at v
  rw [bandMass (by linarith)]
  linarith [congrArg (fun z => a*z) (complementary μ)]

theorem exactCoverage (h : Sizes a k) (hL : tail L = k/2) (hc : calibrated a k 0 L c) :
    normal.real (band c 0) = 1-a := by
  rw [bandMass (criticalBounds h le_rfl hL.le hc).1,add_zero,sub_zero,exactSize h hL hc]
  ring

namespace Study
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (D : Ω → Study) {M θ u s S : ℝ}

/-- Joint Gaussianity of the entire event study is unnecessary here.
Only the entry contrast needs the stated law. -/
structure Experiment (P : Measure Ω) (M θ u s S : ℝ) : Prop where
  bound : |u| ≤ M
  scale : ∀ ω, (D ω).scale = s
  largest : ∀ ω, (D ω).largest = S
  law : HasLaw (fun ω => ((D ω).center - θ - u) / s) normal P

omit [IsProbabilityMeasure P] in
theorem acceptance (e : Experiment D P M θ u s S) (h : Sizes a k)
    (hL : tail L ≤ k/2) (hc : calibrated a k (M/S) L c) :
    P.real {ω | (D ω).pass M θ L c} = normal.real (band (M/s+c) (u/s)) := by
  have hm := (abs_nonneg u).trans e.bound
  let Z := fun ω => ((D ω).center - θ - u) / s
  have eq : {ω | (D ω).pass M θ L c} = {ω | Z ω ∈ band (M/s+c) (u/s)} := by
    ext ω
    have pos : 0 < s := (e.scale ω) ▸ (D ω).scalePos
    have hq : calibrated a k (M/(D ω).largest) L c := by rw [e.largest]; exact hc
    simp only [Set.mem_ofPred_eq, (D ω).interval h hm hL hq, e.scale, band, Set.mem_Icc, Z, abs_le]
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> field_simp at l r ⊢ <;> linarith
  rw [eq,measureReal_def,e.law.measure_eq (p := fun z => z ∈ band (M/s+c) (u/s)) measurableSet_Icc]
  rfl

theorem coverage (e : Experiment D P M θ u s S) (h : Sizes a k)
    (hL : tail L ≤ k/2) (hc : calibrated a k (M/S) L c) :
    1-a ≤ P.real {ω | (D ω).pass M θ L c} := by
  rw [acceptance D e h hL hc]
  obtain ⟨ω⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have w := (D ω).widths ((abs_nonneg u).trans e.bound)
  rw [e.scale,e.largest] at w
  have pos : 0 < s := (e.scale ω) ▸ (D ω).scalePos
  apply coverShift h w.1 w.2 hL hc
  rw [abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right e.bound pos.le

end Study

end
end CausalEconometrics.Honest
