import ProfileInference.PanelCluster

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

namespace Design
variable {Ω : Type*} [MeasurableSpace Ω] (H : Design Ω) (z : Profile) (i : Time)

def oracle (t : Ω) :=
  continuousScore (H.D z i t) (H.R z i t) 0 (outcomeMean (dev i z.2)) (slope (dev i z.2)) v

theorem boundedD (t : Ω) : |H.D z i t| ≤ 1 := by
  have u (j) : H.W z j t ∈ Set.Icc (0:ℝ) 1 := by
    rcases (H.assign z).binary j t with h|h <;> simp [h]
  have b : bar (fun j => H.W z j t) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun j _ => (u j).1) (Nat.cast_nonneg _)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < (5:ℕ))).mpr
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (u j).2)).trans (by simp [Time])
  exact ATT.probabilityGap (u i) b

theorem rInt : Integrable (H.R z i) (H.P z) :=
  (H.yInt z i).sub ((integrable_finsetSum Finset.univ (fun j _ => H.yInt z j)).div_const _)

theorem prodInt {g : Ω → ℝ} (h : Integrable g (H.P z)) :
    Integrable (fun t => H.D z i t*g t) (H.P z) := by
  have := H.prob z
  apply h.bdd_mul (c := 1) ((H.assign z).dmInt i).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact H.boundedD z i t

theorem oracleAt :
    (∫ t, H.oracle z i t ∂H.P z) =
      slope (dev i z.2) + k z.1 * hidden z / averageK := by
  have := H.prob z
  let a := slope (dev i z.2)
  let m := outcomeMean (dev i z.2)
  have e (t) : H.oracle z i t =
      a + (H.D z i t*H.R z i t - m*H.D z i t - a*(H.D z i t)^2)/v := by
    unfold oracle continuousScore a m
    ring
  have di : Integrable (H.D z i) (H.P z) := (H.assign z).dmInt i
  have si : Integrable (fun t => (H.D z i t)^2) (H.P z) := by
    simp_rw [sq]
    exact H.prodInt z i di
  have j := H.prodInt z i (H.rInt z i)
  have l := di.const_mul m
  have h := si.const_mul a
  have r := ((j.sub l).sub h).div_const v
  have cov : (∫ t, H.D z i t*H.R z i t ∂H.P z) =
      varianceAt 5 (propensity z.1)*localSlope (tau z) i :=
    (H.assign z).outcome _ _ _ i (by decide) (H.errorInt z i) (H.cross z i)
  simp_rw [e]
  erw [integral_add (integrable_const _) r,integral_div,integral_sub (j.sub l) h,
    integral_sub j l,integral_const_mul,integral_const_mul,H.treatment,cov,
    (H.assign z).dmSquare,integral_const,probReal_univ,one_smul,signalAt,varAt]
  have pos := averageKPos
  unfold a v
  field_simp
  ring

/-- Average the actual continuous-treatment oracle score over both
stages of the panel law. The equality of the two means is design specific. -/
theorem oracleMean :
    (∫ z, (∫ t, H.oracle z i t ∂H.P z) ∂profiles) = ∫ z, tau z i ∂profiles := by
  have a : Integrable (fun u => slope (dev i u)) shocks :=
    (integrable_const _).add ((devInt i).const_mul _)
  have b : Integrable (fun z => k z.1*hidden z) profiles :=
    hiddenInt.bdd_mul (c := 1) (kMeas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact kUnit _)
  have zero : (∫ z, k z.1*hidden z ∂profiles) = 0 := by
    apply oddZero
    intro z
    rw [kFlip,hiddenFlip,mul_neg]
  simp_rw [H.oracleAt]
  rw [integral_add (a.comp_snd firms) (b.div_const _),integral_div,zero,
    integral_fun_snd (fun u => slope (dev i u)),slopeMean,effectMean]
  simp

end Design

end
end CausalEconometrics.Panel
