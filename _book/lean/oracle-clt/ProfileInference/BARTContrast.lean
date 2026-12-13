import ProfileInference.BARTTree

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def share (g : I → J) (j : J) :=
  ((Data.units g j).card : ℝ) / Fintype.card I

def average (g : I → J) (x : J → ℝ) :=
  (∑ i, x (g i)) / Fintype.card I

def effect (a b : I → J) (x : J → ℝ) := average a x - average b x

def balance (a b : I → J) (j : J) := share a j - share b j

theorem weightedAverage (g : I → J) (x : J → ℝ) :
    average g x = ∑ j, share g j * x j := by
  rw [average,← Finset.sum_fiberwise Finset.univ g,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [share,Data.units,div_mul_eq_mul_div]
  congr 1
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i h
  rw [(Finset.mem_filter.mp h).2]

theorem contrastWeights (a b : I → J) (x : J → ℝ) :
    effect a b x = ∑ j, balance a b j * x j := by
  simp only [effect,weightedAverage,balance,sub_mul,Finset.sum_sub_distrib]

omit [Fintype J] [DecidableEq J] in
theorem noTreatment {P : Type} (t : Tree P J) {d : P} (h : t.avoids d)
    (a b : I → P → ℝ) (same : ∀ i p, p ≠ d → a i p = b i p) (x : J → ℝ) :
    effect (fun i => t.route (a i)) (fun i => t.route (b i)) x = 0 := by
  have e : (fun i => t.route (a i)) = fun i => t.route (b i) :=
    funext fun i => t.sameLeaf h (same i)
  rw [e,effect,sub_self]

variable (a b : I → J) (L : J → Leaf)

def noiseWeight (j : J) := balance a b j / Real.sqrt (L j).precision

theorem centeredUpdate (z : J → ℝ) :
    effect a b (update L z) - effect a b (fun j => (L j).mean) =
      ∑ j, noiseWeight a b L j * z j := by
  rw [contrastWeights,contrastWeights,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold noiseWeight update Leaf.draw
  ring

theorem varianceForm :
    ∑ j, (noiseWeight a b L j)^2 = ∑ j, (balance a b j)^2 * (L j).variance := by
  apply Finset.sum_congr rfl
  intro j _
  rw [noiseWeight,div_pow,Real.sq_sqrt (L j).precisionPos.le,Leaf.variance]
  ring

/-- Law for the contribution of one tree, given the other trees,
its new partition and the noise scale in force at the update. -/
theorem contrastGaussian :
    (posterior L).map (fun x => effect a b x - effect a b (fun j => (L j).mean)) =
    gaussianReal 0 (∑ j, (balance a b j)^2 * (L j).variance).toNNReal := by
  have mp := sampleLeaves L
  have m : Measurable (effect a b) := by unfold effect average; fun_prop
  rw [← mp.map_eq,Measure.map_map (m.sub_const _) mp.measurable,← varianceForm]
  have ev (j : J) := (measurePreserving_eval (fun _ : J => Leaf.standard) j).hasLaw
  have e : (fun x => effect a b x - effect a b (fun j => (L j).mean)) ∘ update L =
      fun z => ∑ j, noiseWeight a b L j * z j := funext (centeredUpdate a b L)
  rw [e]
  apply ContinuousTreatment.doseContrastGaussian (draws J) (fun j z => z j)
    (noiseWeight a b L)
  · exact fun j => (ev j).hasGaussianLaw
  · exact iIndepFun_pi (X := fun _ : J => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  · intro j
    exact ((ev j).identDistrib HasLaw.id).integral_eq.trans integral_id_gaussianReal
  · intro j
    exact ((ev j).identDistrib HasLaw.id).variance_eq.trans
      (variance_id_gaussianReal.trans NNReal.coe_one)

end
end CausalEconometrics.BART
