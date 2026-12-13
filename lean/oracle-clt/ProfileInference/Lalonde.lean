import ProfileInference.LalondeData
import ProfileInference.LalondeSound
import ProfileInference.EntropyMinimum

namespace CausalEconometrics.Entropy.Lalonde

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem counts : rows.length = 614 ∧ total rows flag = 185 := by decide +kernel

theorem floorValue : 0 < denominator ∧ 0 < floorUnits ∧
    floorUnits * 51985 = 18 * denominator := by decide +kernel

theorem scalePos : ∀ j, 0 < scales j := by decide +kernel

theorem constant : (rows.all fun r => r.feature 0 == scales 0) = true := by decide +kernel

theorem dataBalance : ∀ j, checkColumn rows floorUnits denominator j = true := by decide +kernel

theorem rankOne : checkRank rows true treatedRank = true := by decide +kernel
theorem rankZero : checkRank rows false controlRank = true := by decide +kernel

theorem white : scales 4 = 1 ∧ total rows whiteTreated = 18 ∧ total rows whiteControl = 281 := by
  decide +kernel

theorem floorRatio {n d : ℕ} (pos : 0 < d) (eq : n * 51985 = 18 * d) :
    (n:ℝ)/d = 18/51985 := by
  rw [div_eq_div_iff (Nat.cast_pos.mpr pos).ne' (by norm_num)]
  exact_mod_cast eq

theorem achieved : HasFloor rows scales (weights rows floorUnits denominator) (18/51985) := by
  have eq := floorRatio floorValue.1 floorValue.2.2
  rw [← eq]
  exact floorFromInteger counts.1 counts.2 floorValue.1 scalePos dataBalance

theorem maximumFloor :
    IsGreatest {δ | ∃ v, HasFloor rows scales v δ} (18/51985) := by
  refine ⟨⟨_,achieved⟩,?_⟩
  rintro δ ⟨v,hv⟩
  exact floorUpper counts.1 counts.2 white.1 white.2.1 white.2.2 hv

/-- Both outcome Gram matrices are nonsingular at the empirical fit.
This verifies the design hypotheses, not the outcome model or causal assumptions. -/
theorem empiricalModel : Model (features rows scales) (assignment rows) (empirical rows) :=
  certifiedModel counts.1 counts.2 scalePos constant rankOne rankZero (by norm_num) achieved

theorem uniqueCoefficients :
    ∃! b, moments (features rows scales) (assignment rows) (empirical rows,b) = 0 := by
  obtain ⟨b,hb,rank⟩ := empiricalModel.feasible
  exact ⟨b,hb,fun _ he => uniqueTilt empiricalModel.positive empiricalModel.binary hb rank he⟩

theorem uniqueWeights :
    ∃! w, Feasible (features rows scales) (assignment rows) (empirical rows) w ∧
      ∀ v, Feasible (features rows scales) (assignment rows) (empirical rows) v →
        loss (empirical rows) w ≤ loss (empirical rows) v := by
  obtain ⟨b,hb,_⟩ := empiricalModel.feasible
  exact uniqueMinimum empiricalModel.positive empiricalModel.binary empiricalModel.intercept
    ((finiteBalanceIff _ empiricalModel.positive empiricalModel.binary).mp ⟨b,hb⟩)

/-- The chapter uses probability weights and a uniform control reference. -/
theorem normalizedCriterion {v : Fin rows.length → ℝ}
    (hv : Feasible (features rows scales) (assignment rows) (empirical rows) v) :
    loss (empirical rows) v =
      (185/614) * (loss (fun _ => 1/429) (fun i => v i / (185/614)) + Real.log (185/429)) := by
  have mass := hv.total empiricalModel.intercept
  have size : (rows.length : ℝ) = 614 := by rw [counts.1]; norm_num
  rw [proportion counts.2,size] at mass
  have unif : empirical rows = fun _ => 1/614 := by
    funext i
    unfold empirical
    rw [size]
  rw [unif,normalizedLoss (by norm_num : (0:ℝ) < 1/614) (by norm_num : (0:ℝ) < 1/429)
    (by norm_num) mass]
  norm_num

end CausalEconometrics.Entropy.Lalonde
