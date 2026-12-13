import ProfileInference.EventHorizon

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

/-- A shared pre-adoption state, intercepts and innovations. The two shocks
include the respective intercepts, which may vary by unit. -/
structure Joint (r β g h y₀ x₀ : ℝ) (u v δ y x : ℕ → ℝ) : Prop where
  outcomeEq : y = outcome r y₀ (fun k => u k + δ k + β*x k)
  adjustment : x = outcome h x₀ (fun k => v k + g * (match k with
    | 0 => y₀
    | j+1 => y j))

variable {r β g h y₀ x₀ : ℝ} {u v δ y x yc xc : ℕ → ℝ}
  (ht : Joint r β g h y₀ x₀ u v δ y x) (hc : Joint r β g h y₀ x₀ u v 0 yc xc)

include ht hc

theorem channels (k : ℕ) :
    (y-yc) k = response r δ k + β * response r (x-xc) k := by
  rw [Pi.sub_apply,ht.outcomeEq,hc.outcomeEq,difference,← superposition]
  congr 2
  ext t
  simp only [Pi.sub_apply,Pi.zero_apply]
  ring

theorem adjustmentImpact : (x-xc) 0 = 0 := by
  simp [ht.adjustment,hc.adjustment,outcome]

theorem impact : (y-yc) 0 = δ 0 := by
  rw [channels ht hc]
  simp [response,adjustmentImpact ht hc]

theorem adjustmentStep (k : ℕ) :
    (x-xc) (k+1) = h * (x-xc) k + g * (y-yc) k := by
  simp only [Pi.sub_apply,ht.adjustment,hc.adjustment,outcome]
  ring

theorem totalStep (k : ℕ) :
    (y-yc) (k+1) = r * (y-yc) k + δ (k+1) + β * (x-xc) (k+1) := by
  rw [channels ht hc,channels ht hc k,update,update r (x-xc) k]
  ring

theorem onePeriod :
    (y-yc) 1 = (r + β*g) * δ 0 + δ 1 := by
  rw [totalStep ht hc 0,adjustmentStep ht hc 0,adjustmentImpact ht hc,impact ht hc]
  ring

theorem reduced (k : ℕ) :
    (y-yc) (k+2) = (r + β*g + h) * (y-yc) (k+1) -
      r*h*(y-yc) k + δ (k+2) - h * δ (k+1) := by
  rw [totalStep ht hc (k+1),adjustmentStep ht hc (k+1),totalStep ht hc k]
  ring

theorem beyondWindow (J : ℕ) (hw : ∀ k, J < k → δ k = 0) {k : ℕ} (hk : J ≤ k) :
    (y-yc) (k+2) = (r + β*g + h) * (y-yc) (k+1) - r*h*(y-yc) k := by
  rw [reduced ht hc,hw _ (by omega),hw _ (by omega)]
  ring

theorem adjustedRatio (J : ℕ) (hw : δ (J+1) = 0) (hne : (y-yc) J ≠ 0) :
    ((y-yc) (J+1) - β * (x-xc) (J+1)) / (y-yc) J = r := by
  rw [totalStep ht hc J,hw,add_zero,add_sub_cancel_right]
  exact mul_div_cancel_right₀ r hne

end
end CausalEconometrics.DynamicDID
