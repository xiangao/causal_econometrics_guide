import ProfileInference.CoxMaximum

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
open Timeline
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}
  {n i k : ℕ} {f : Past J → ℝ}

def exiting (D : Design Z J) (U : ℕ → Ω → Z) (n : ℕ) (ω : Ω) : Order n :=
  (arrange n (D.trace U ω)).choose

omit [MeasurableSpace Z] [MeasurableSpace Ω] in
theorem ordered (D : Design Z J) (U : ℕ → Ω → Z) (n : ℕ) (b d : J → ℝ) :
    D.increment U (fun _ _ _ => 0) b d n (D.exiting U n) =
      fun k ω => if k < n then slot n b d (D.trace U ω) k
      else D.entry U (fun _ _ _ => 0) b d n ω ((D.exiting U n ω).index k) / Real.sqrt n := by
  funext k ω
  by_cases p : k < n
  · let i := (D.exiting U n ω).index k
    have l : i < n := ((D.exiting U n ω).keep k).mp p
    have e : Timeline.pos n (D.trace U ω) i = k := (arrange n (D.trace U ω)).choose_spec k p
    rw [ite_eq_left p,selected b d l e]
    have a : D.weight (fun j => U j ω) (fun _ => 0) i b =
        Timeline.weight b (D.trace U ω) (D.y (U i ω)) := by
      funext j
      simp [weight,base,Timeline.weight,trace,panel,draw,ite_mul]
      rfl
    change D.slope (fun j => U j ω) (fun _ => 0) n i b d / Real.sqrt n = _
    rw [slope,a]
    change (if D.event (U i ω) then diff n b d (D.trace U ω) (D.y (U i ω)) i else 0) / _ = _
    rw [ite_div,zero_div]
    rfl
  rw [ite_eq_right p]
  rfl

namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem traceMeas : Measurable (D.trace U) :=
  h.panelMeas.comp (Measurable.of_eval data.meas)

theorem centered (law : D.Hazard P τ b Λ) (d : J → ℝ) (n : ℕ) :
    Sequential.Centered μ n (D.increment U (fun _ _ _ => 0) b d n (D.exiting U n))
      (fun ω => radius n d (fun i => D.x (U i ω))) := by
  rw [ordered]
  constructor
  · intro k p
    simp only [p,↓reduceIte]
    exact slotMeas (h.traceMeas data) n b d k
  · exact (radiusMeas n d).comp (Measurable.of_eval fun i =>
      (Measurable.of_eval h.mx).comp (data.meas i))
  · filter_upwards with ω
    intro k p
    rw [ite_eq_left p]
    exact slotBound n b d (D.trace U ω) p
  intro k p
  let t := fun ω => past n b d k (D.trace U ω)
  have v : Measurable[MeasurableSpace.comap t inferInstance] t := Measurable.of_comap_le le_rfl
  refine ⟨MeasurableSpace.comap t inferInstance,(radiusMeas n d).comp v.fst,?_,?_⟩
  · intro j l
    have e : (fun ω => if j < n then slot n b d (D.trace U ω) j else
        D.entry U (fun _ _ _ => 0) b d n ω ((D.exiting U n ω).index j)/Real.sqrt n) =
        fun ω => (t ω).2 j := by simp [t,past,l,l.trans p]
    rw [e]
    exact (measurable_pi_apply j).comp v.snd
  intro g mg bound
  simp only [p,↓reduceIte]
  exact Sequential.complexTest (pastMeas (h.traceMeas data) n b d k)
    (h.slotInt data n b d k) (fun _ _ mf m l => h.slotZero data law n d k mf m l)
    g mg bound

theorem sequentialLaw (law : D.Hazard P τ b Λ) :
    D.SequentialLaw μ U (fun _ _ _ => 0) b :=
  fun d => ⟨D.exiting U,fun n ω => radius n d (fun i => D.x (U i ω)),
    h.centered data law d,h.small data d⟩

end Regular
end Design

end
end CausalEconometrics.Cox
