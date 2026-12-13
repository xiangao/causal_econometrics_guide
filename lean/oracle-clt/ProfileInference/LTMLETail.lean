import ProfileInference.LTMLEFit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

theorem support : population.IsOpenPosMeasure := by
  let : normal.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:NNReal) ≠ 0)).isOpenPosMeasure
  let : (Measure.count (α := Path)).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have ac : reference ≪ histories := by
    apply withDensity_absolutelyContinuous'
    · have := chanceMeas
      exact (by fun_prop : Measurable (fun h => (chance h : ENNReal))).aemeasurable
    filter_upwards with h
    exact ENNReal.coe_ne_zero.mpr (show 0 < chance h from massPos h).ne'
  let : histories.IsOpenPosMeasure := ac.isOpenPosMeasure
  infer_instance

/-- These subjects took the first treatment only. The final weight
is zero and the intermediate residual is greater than one. -/
def tail (δ : ℝ) : Set Record :=
  {z | z.1.2 = (true,false) ∧ 2 < z.1.1.2 ∧ δ⁻¹ + 1 < (action true z.1.1.1)⁻¹}

theorem tailOpen (δ : ℝ) : IsOpen (tail δ) := by
  have h : IsOpen {z : Record | z.1.2 = (true,false)} :=
    (isOpen_discrete ({(true,false)} : Set Path)).preimage (continuous_snd.comp continuous_fst)
  have g : Continuous (fun z : Record => (action true z.1.1.1)⁻¹) := by
    simp_rw [inverse]
    fun_prop
  exact h.inter ((isOpen_lt (continuous_const (y := (2:ℝ))) (by fun_prop : Continuous
    (fun z : Record => z.1.1.2))).inter (isOpen_lt (continuous_const (y := δ⁻¹+1)) g))

theorem tailPositive {δ : ℝ} (h : 0 < δ) : 0 < population (tail δ) := by
  let := support
  apply (tailOpen δ).measure_pos population
  obtain ⟨t,e⟩ := (tendsto_sigmoid_atBot.eventually
    (gt_mem_nhds (show 0 < (δ⁻¹+1)⁻¹ by positivity))).exists
  let x := (t+1/2)*5/4
  refine ⟨(((x,3),true,false),0),rfl,by norm_num,?_⟩
  have g : action true x < (δ⁻¹+1)⁻¹ := by
    change sigmoid (odds x) < _
    rw [show odds x = t by unfold odds x; ring]
    exact e
  exact (lt_inv_comm₀ (by positivity) (pos true x)).mpr g

def hit (δ : ℝ) := (tail δ).indicator (fun _ => (1:ℝ))

theorem unitError {δ : ℝ} (h : 0 < δ) (z : Record) (f : Input) (p : δ ≤ f.p) :
    hit δ z ≤ ((fitted true z f).noise (policy true z))^2 := by
  by_cases t : z ∈ tail δ
  · rw [hit,Set.indicator_of_mem t]
    obtain ⟨⟨⟨x,v⟩,⟨a,b⟩⟩,e⟩ := z
    obtain ⟨r,hv,ht⟩ := t
    change (a,b) = (true,false) at r
    cases r
    change 2 < v at hv
    change δ⁻¹ + 1 < (action true x)⁻¹ at ht
    have eq : ((fitted true (((x,v),true,false),e) f).noise
        (policy true (((x,v),true,false),e))) = (f.p⁻¹-(action true x)⁻¹)*(v/2) := by
      simp [fitted,policy,LMTP.Fit.noise,LMTP.Fit.dw,LMTP.Fit.dp,weights,LMTP.regression,q₁,q₂,L]
      ring_nf
      simp
    rw [eq]
    have le : f.p⁻¹-(action true x)⁻¹ ≤ -1 := by
      have m := one_div_le_one_div_of_le h p
      simp only [one_div] at m
      linarith
    have lt := mul_le_mul_of_nonneg_right le (by linarith : 0 ≤ v/2)
    nlinarith [sq_nonneg ((f.p⁻¹-(action true x)⁻¹)*(v/2)+1)]
  rw [hit,Set.indicator_of_notMem t]
  exact sq_nonneg _

end
end CausalEconometrics.LTMLE
