import ProfileInference.LTMLEBayes

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

/-- Under either intervention, Y = q₁ + V/2 + E. The common
baseline term cancels. Use the tilted assignment probabilities for
each remaining residual and the tilted law of observed records. -/
def innovation (w : Record → ℝ) (z : Record) :=
  (if z.1.2.1 then (step₀ w (first z.1))⁻¹ else -(step₀ w (first z.1))⁻¹) *
    (z.1.1.2/2)

def finalNoise (w : Record → ℝ) (z : Record) :=
  let k := (step₀ w (first z.1)*step₁ w z.1)⁻¹
  ((if z.1.2 = (true,true) then k else 0) -
    (if z.1.2 = (false,false) then k else 0))*z.2

def intervention (w : Record → ℝ) :=
  let law := population.withDensity (fun z => ENNReal.ofReal (w z))
  3/2 + (∫ z, innovation w z ∂law) + ∫ z, finalNoise w z ∂law

theorem reciprocal {g r p : ℝ} (h : g*r = p) (a : 0 < p) : g⁻¹ = r*p⁻¹ := by
  have m : g ≠ 0 := left_ne_zero_of_mul (h ▸ a.ne' : g*r ≠ 0)
  field_simp
  nlinarith

theorem path {s : Record → ℝ} (h : Test s) :
    (fun t => intervention (tilt s t)) =ᶠ[𝓝 0] pathEffect s := by
  filter_upwards [cancellation h,h.positive] with t e p
  have a (z : Record) : innovation (tilt s t) z = oneRatio s t (first z.1)*initial z := by
    rw [innovation,reciprocal (e z.1).1 (pos _ _)]
    rcases z with ⟨⟨x,b,d⟩,u⟩
    cases b <;> simp [initial,early] <;> ring
  have b (z : Record) : finalNoise (tilt s t) z = twoRatio s t z.1*delayed z := by
    unfold finalNoise
    rw [reciprocal (e z.1).2 (massPos _)]
    rcases z with ⟨⟨x,b,d⟩,u⟩
    cases b <;> cases d <;> simp [delayed,loading,mass,joint] <;> ring
  dsimp only [intervention,pathEffect,term]
  rw [densityIntegral (h.tilted t) (fun z => (p z).le),
    densityIntegral (h.tilted t) (fun z => (p z).le),funext a,funext b]

theorem represents : Represents population intervention oracle := by
  intro s h
  exact (gradient h.toTest).congr_of_eventuallyEq (path h.toTest)

theorem atOrigin : intervention (fun _ => 1) = 3/2 := by
  have e := (path (testConst 0)).self_of_nhds
  have a := firstZero (fun _ => 1) (testConst 1)
  have b := lastZero (fun _ => 1) (testConst 1)
  have w : tilt (fun _ : Record => 0) 0 = fun _ => 1 := by ext; simp [tilt]
  have u : oneRatio (fun _ => 0) 0 = fun _ => 1 := by ext; simp [oneRatio,ratio,tilt]
  have v : twoRatio (fun _ => 0) 0 = fun _ => 1 := by ext; simp [twoRatio,u,ratio,tilt]
  unfold pathEffect term at e
  rw [w,u,v] at e
  simp only [w,one_mul] at e a b
  rw [a,b,add_zero,add_zero] at e
  exact e

end
end CausalEconometrics.LTMLE
