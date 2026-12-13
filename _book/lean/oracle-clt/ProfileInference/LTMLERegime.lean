import ProfileInference.LTMLEOracle
import ProfileInference.LMTPInterval

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open LMTP (Truth Weight regression)

/-- First regression under (a,a) and final regression given L1=m. -/
def q₁ (a : Bool) (x : ℝ) := 3/2*value a + 3/4*x
def q₂ (a : Bool) (x m : ℝ) := value a + (x+m)/2
def outcome (z : Record) :=
  (value z.1.2.1 + value z.1.2.2 + z.1.1.1 + L z.1.2.1 z.1.1)/2 + z.2

theorem outcomeMean (a : Bool) (x : Covariates) :
    ∫ e, outcome ((x,a,a),e) ∂normal = q₂ a x.1 (L a x) := by
  unfold outcome
  dsimp only
  have i : Integrable (fun z => z) normal := IsGaussian.integrable_id
  rw [integral_add (integrable_const _) i,integral_id_gaussianReal]
  simp [q₂]; ring

theorem nextMean (a : Bool) (x : ℝ) :
    ∫ v, q₂ a x (L a (x,v)) ∂normal = q₁ a x := by
  have e (v : ℝ) : q₂ a x (L a (x,v)) = q₁ a x + (1/2)*v := by
    unfold q₂ q₁ L; ring
  simp_rw [e]
  have i : Integrable (fun z => z) normal := IsGaussian.integrable_id
  rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul,integral_id_gaussianReal]
  simp

theorem effect :
    (∫ x, q₁ true x ∂normal) - (∫ x, q₁ false x ∂normal) = 3/2 := by
  have i : Integrable (fun z => z) normal := IsGaussian.integrable_id
  unfold q₁
  rw [integral_add (integrable_const _) (i.const_mul _),
    integral_add (integrable_const _) (i.const_mul _)]
  norm_num [value]

def weights (a : Bool) (h : History) (p g : ℝ) : Weight :=
  ⟨if h.2.1 = a then p⁻¹ else 0,if h.2 = (a,a) then g⁻¹ else 0⟩

def policy (a : Bool) (z : Record) : Truth :=
  let b := q₁ a z.1.1.1
  let q := q₂ a z.1.1.1 (L z.1.2.1 z.1.1)
  ⟨weights a z.1 (action a z.1.1.1) (joint a z.1.1),regression b b q q (outcome z)⟩

theorem row (a : Bool) (z : Record) :
    (policy a z).row = q₁ a z.1.1.1 +
      (if z.1.2.1 = a then (action a z.1.1.1)⁻¹ * (z.1.1.2/2) else 0) +
      (if z.1.2 = (a,a) then (joint a z.1.1)⁻¹ * z.2 else 0) := by
  rcases z with ⟨⟨x,b,d⟩,e⟩
  cases a <;> cases b <;> cases d <;>
    simp [policy,Truth.row,LMTP.score,LMTP.correction,regression,weights,q₁,q₂,L,outcome] <;> ring_nf <;> simp

theorem pairedRow (z : Record) :
    (policy true z).row - (policy false z).row - 3/2 = oracle z := by
  rw [row,row]
  rcases z with ⟨⟨x,b,d⟩,e⟩
  cases b <;> cases d <;>
    simp [oracle,early,delayed,loading,q₁,value] <;> ring

end
end CausalEconometrics.LTMLE
