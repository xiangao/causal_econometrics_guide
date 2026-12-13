import ProfileInference.DoseSurface

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def spike (d a : ℝ) : Surface := fun t _ => if t = d then a else 0

omit [IsProbabilityMeasure μ] in
theorem outside {d : ℝ} (hn : μ {d} = 0) : ∀ᵐ g ∂μ, g ≠ d := by
  rw [ae_iff]
  simpa using hn

theorem spikeRegular (d a : ℝ) : (surface (spike d a)).Regular μ := by
  apply surfaceRegular
  · exact Measurable.ite (measurableSet_singleton d) measurable_const measurable_const
  · have e : (fun g => spike d a g g) = ({d} : Set ℝ).indicator (fun _ => a) := by
      ext g; by_cases h : g = d <;> simp [spike,h]
    rw [e]
    exact (integrable_const a).indicator (measurableSet_singleton d)
  · intro t; exact integrable_const _

theorem spikeStrong (s : Design μ) (d a g : ℝ) :
    (surface (spike d a)).own g = treated μ ((surface (spike d a)).path g) := by
  rw [surfaceOwn,surfacePath]
  exact (s.const _).symm

theorem spikeTarget (s : Design μ) {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (surface (spike d a)).diagonal d = a ∧ (surface (spike d a)).ate μ d = a := by
  have hz (g) : spike d a 0 g = 0 := ite_eq_right hd.ne
  rw [Study.diagonal,surfaceGain,hz,sub_zero,surfaceATE _ _ hz]
  have eq : spike d a d = fun _ => a := by ext; simp [spike]
  rw [eq,s.const]
  exact ⟨rfl,rfl⟩

/-- Even pointwise strong trends and ordinary trends do not determine a
value at a massless dose without regularity across interventions. -/
theorem freeAtNull (s : Design μ) {d : ℝ} (hd : 0 < d) (hn : μ {d} = 0) (a b : ℝ) :
    let M := surface (spike d a)
    let N := surface (spike d b)
    M.Regular μ ∧ N.Regular μ ∧ M.parallel μ ∧ N.parallel μ ∧
      M.strong μ ∧ N.strong μ ∧ M.law μ = N.law μ ∧
      M.diagonal d = a ∧ M.ate μ d = a ∧ N.diagonal d = b ∧ N.ate μ d = b := by
  intro M N
  refine ⟨spikeRegular _ _,spikeRegular _ _,surfacePT (fun _ => ite_eq_right hd.ne),
    surfacePT (fun _ => ite_eq_right hd.ne),Eventually.of_forall (spikeStrong s d a),
    Eventually.of_forall (spikeStrong s d b),surfaceLaw ?_,(spikeTarget s hd a).1,
    (spikeTarget s hd a).2,spikeTarget s hd b⟩
  filter_upwards [outside hn] with g hg
  simp [spike,hg]

omit [IsProbabilityMeasure μ] in
/-- Versions for separate fixed interventions cannot just be evaluated
on the diagonal. Their exceptional groups can depend on the intervention. -/
theorem diagonalTrap (diffuse : ∀ d > 0, μ {d} = 0) :
    let H : Surface := fun d g => if 0 < d ∧ g = d then 1 else 0
    (∀ d, H d =ᵐ[μ] fun _ => 0) ∧ (∀ g > 0, H g g = 1) := by
  intro H
  constructor
  · intro d
    by_cases hd : 0 < d
    · filter_upwards [outside (diffuse d hd)] with g hg
      simp [H,hg]
    · exact Eventually.of_forall fun _ => ite_eq_right fun h => hd h.1
  · intro g hg; simp [H,hg]

end
end CausalEconometrics.ContinuousDiD
