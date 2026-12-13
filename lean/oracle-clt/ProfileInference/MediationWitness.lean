import ProfileInference.MediationNatural

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Witness

/-- The eight equiprobable records encode A, M(0), M(1). -/
abbrev UnitType := Bool × Bool × Bool

def count (f : UnitType → Bool) := ∑ u : UnitType, (f u).toNat

def med (a : Bool) (u : UnitType) := if a then u.2.2 else u.2.1

def y (agree a m : Bool) (u : UnitType) := a && ((m == u.2.1) == agree)

def row (agree : Bool) (u : UnitType) : UnitType :=
  (u.1,med u.1 u,y agree u.1 (med u.1 u) u)

def nested (agree a c : Bool) (u : UnitType) := y agree a (med c u) u

theorem support : ∀ a m : Bool, count (fun u => (u.1 == a) && (med a u == m)) = 2 := by
  decide +kernel

theorem measured : ∀ v : UnitType,
    count (fun u => row true u == v) = count (fun u => row false u == v) := by
  decide +kernel

theorem randomMediator : ∀ a c m : Bool,
    2 * count (fun u => (u.1 == a) && (med c u == m)) = count (fun u => med c u == m) := by
  decide +kernel

theorem randomTreatment : ∀ l a c m : Bool,
    2 * count (fun u => (u.1 == a) && y l c m u) = count (y l c m) := by
  decide +kernel

theorem withinArm : ∀ l a m : Bool,
    2 * count (fun u => (u.1 == a) && (med a u == m) && y l a m u) =
      count (fun u => (u.1 == a) && y l a m u) := by
  decide +kernel

theorem endpoints : ∀ l : Bool, count (nested l false false) = 0 ∧
    count (nested l true true) = 4 ∧ count (nested l true false) = if l then 8 else 0 := by
  decide +kernel

end Witness

/-- Direct effect with the treated mediator law minus direct effect
with the untreated law. Reversing the order changes the indirect effect
by the opposite amount. -/
theorem orders (p₀ p₁ q₀₀ q₀₁ q₁₀ q₁₁ : ℝ) :
    let mix (p x y : ℝ) := (1-p)*x+p*y
    let a := mix p₀ q₀₀ q₀₁
    let b := mix p₁ q₀₀ q₀₁
    let c := mix p₀ q₁₀ q₁₁
    let d := mix p₁ q₁₀ q₁₁
    (d-b)-(c-a) = (p₁-p₀)*((q₁₁-q₁₀)-(q₀₁-q₀₀)) ∧
    (c-a)+(d-c) = d-a ∧ (d-b)+(b-a) = d-a := by
  dsimp only
  constructor
  · ring
  constructor <;> ring

end
end CausalEconometrics.Mediation
