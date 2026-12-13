import ProfileInference.DoseSpike

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

namespace Example
def half := ENNReal.ofReal (1 / 2)
def mix : Measure ℝ := half • (Measure.dirac 0 + volume.restrict (Ioc 1 2))

theorem halfPos : 0 < half := ENNReal.ofReal_pos.mpr (by norm_num)

instance : IsProbabilityMeasure mix where
  measure_univ := by
    simp only [mix,_root_.smul_apply,smul_eq_mul,_root_.add_apply,measure_univ,
      Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [show (2:ℝ)-1=1 by norm_num,ENNReal.ofReal_one,mul_add,mul_one]
    unfold half
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem restrictPos : mix.restrict pos = half • volume.restrict (Ioc 1 2) := by
  have h : pos ∩ Ioc (1:ℝ) 2 = Ioc 1 2 :=
    inter_eq_self_of_subset_right fun _ hx => lt_trans zero_lt_one hx.1
  have a : (Measure.dirac (0:ℝ)).restrict pos = 0 := by
    apply Measure.restrict_eq_zero.mpr
    simp [pos]
  rw [mix,Measure.restrict_smul,Measure.restrict_add,a,zero_add,
    Measure.restrict_restrict posMeas,h]

theorem posMass : mix pos = half := by
  rw [← Measure.restrict_apply_univ,restrictPos,_root_.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

theorem design : Design mix where
  nonneg := by
    rw [ae_iff]
    have e : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext; simp
    have z : Iio (0:ℝ) ∩ Ioc 1 2 = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (not_lt.mpr (le_trans zero_le_one hx.2.1.le)) hx.1
    rw [e,mix,_root_.smul_apply,_root_.add_apply,Measure.restrict_apply measurableSet_Iio,z]
    simp
  atom := by
    rw [mix,_root_.smul_apply,smul_eq_mul,_root_.add_apply,Measure.dirac_apply_of_mem (mem_singleton _)]
    exact mul_ne_zero halfPos.ne' (by simp)
  active := posMass ▸ halfPos.ne'

theorem diffuse {d : ℝ} (hd : 0 < d) : mix {d} = 0 := by
  rw [mix,_root_.smul_apply,_root_.add_apply,Measure.restrict_apply (measurableSet_singleton _)]
  have z : volume ({d} ∩ Ioc (1:ℝ) 2) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton _)
  simp [z,hd.ne]

theorem interior {d : ℝ} (hd : d ∈ Ioo (1:ℝ) 2) : Reached mix d := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd.1
  refine ⟨hd0,fun r hr => ?_⟩
  have op : IsOpen (window d r ∩ Ioo 1 2) :=
    (Metric.isOpen_ball.inter isOpen_Ioi).inter isOpen_Ioo
  have hp := op.measure_pos (μ := volume) ⟨d,⟨Metric.mem_ball_self hr,hd0⟩,hd⟩
  have h : 0 < volume (window d r ∩ Ioc 1 2) :=
    hp.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))
  rw [mix,_root_.smul_apply,smul_eq_mul,_root_.add_apply,
    Measure.restrict_apply (measurableWindow d r)]
  exact mul_ne_zero halfPos.ne' (ne_of_gt (h.trans_le (le_add_self)))

theorem integrate (f : ℝ → ℝ) : treated mix f = ∫ g in (1:ℝ)..2, f g := by
  rw [treated,restrictPos,integral_smul_measure,measureReal_def,posMass,smul_eq_mul,
    intervalIntegral.integral_of_le (by norm_num)]
  exact mul_div_cancel_left₀ _ (ENNReal.toReal_pos halfPos.ne' ENNReal.ofReal_ne_top).ne'

theorem continuousInt {f : ℝ → ℝ} (hf : Continuous f) : Integrable f mix := by
  exact ((integrable_dirac (by simp)).add_measure hf.integrableOn_Ioc).smul_measure
    ENNReal.ofReal_ne_top
end Example

end
end CausalEconometrics.ContinuousDiD
