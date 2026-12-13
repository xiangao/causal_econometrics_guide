import ProfileInference.BinaryIVLaw

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

namespace Pairing
open scoped ENNReal
def coin : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac false + (2:ℝ≥0∞)⁻¹ • Measure.dirac true

instance coinProb : IsProbabilityMeasure coin := by
  constructor
  simp [coin,ENNReal.inv_two_add_inv_two]

abbrev population := coin.prod coin
abbrev UnitSpace := Bool × Bool

open scoped Classical in
theorem atoms (s : Set UnitSpace) :
    population.real s =
      (if (false,false) ∈ s then 1/4 else 0) +
      (if (false,true) ∈ s then 1/4 else 0) +
      ((if (true,false) ∈ s then 1/4 else 0) +
       (if (true,true) ∈ s then 1/4 else 0)) := by
  classical
  simp only [population,coin,Measure.add_prod,Measure.prod_add,Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.dirac_prod_dirac]
  simp [Measure.real,Measure.dirac_apply,Set.indicator]
  split_ifs <;> simp (disch := finiteness) [ENNReal.toReal_add] <;> norm_num

def model (rev : Bool) : Trial UnitSpace where
  Z := Prod.fst
  W := fun z _ => z
  Y := fun d ω => if d then (1 + bit ω.2)/2 else bit (if rev then !ω.2 else ω.2)

theorem valid (r : Bool) : (model r).Randomized population := by
  refine ⟨measurable_fst,fun _ => measurable_const,fun _ => measurable_of_finite _,?_,?_⟩
  · exact indepFun_prod (X := id) (Y := fun u => (model r).latent (false,u))
      measurable_id (measurable_of_finite _)
  · intro z
    rw [atoms]
    cases z <;> norm_num [model]

theorem supported (r : Bool) : (model r).bounded population ∧
    (model r).MonotoneUptake population ∧ population.real (model r).C = 1 := by
  refine ⟨fun d => Eventually.of_forall ?_,Eventually.of_forall ?_,?_⟩
  · rintro ⟨_,u⟩
    cases d <;> cases u <;> cases r <;> norm_num [model,bit]
  · simp [model]
  · rw [atoms]
    norm_num [Trial.C,model]

theorem equalLaw : population.map (model false).obs = population.map (model true).obs := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs,
    Measure.map_apply (measurable_of_finite _) hs]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change population.real _ = population.real _
  rw [atoms,atoms]
  congr 1
  rw [add_comm]
  rfl

theorem harmed :
    population.real {ω | (model false).gain ω < 0} = 0 ∧
    population.real {ω | (model true).gain ω < 0} = 1/2 := by
  rw [atoms,atoms]
  norm_num [Trial.gain,model,bit]

end Pairing

end
end CausalEconometrics.BinaryIV
