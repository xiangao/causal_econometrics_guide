import ProfileInference.EventHorizon

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

/-- The period after the final increment can identify the outcome lag if
covariates are held fixed and a nonzero total remains. -/
theorem tailRatio (r : ℝ) (J : ℕ) (x : ℕ → ℝ)
    (h : response r (window J x) J ≠ 0) :
    response r (window J x) (J+1) / response r (window J x) J = r := by
  rw [update,show window J x (J+1) = 0 by simp [window],add_zero]
  exact mul_div_cancel_right₀ r h

theorem identifiedThroughCutoff (r s : ℝ) (J : ℕ) (x z : ℕ → ℝ)
    (hne : response r (window J x) J ≠ 0)
    (h : ∀ k ≤ J+1, response r (window J x) k = response s (window J z) k) :
    r = s ∧ ∀ j ≤ J, x j = z j := by
  have hl := h J (by omega)
  have hs : response s (window J z) J ≠ 0 := hl ▸ hne
  have he : r = s := by
    calc
      r = _ := (tailRatio r J x hne).symm
      _ = s := by rw [h (J+1) le_rfl,hl,tailRatio s J z hs]
  subst s
  refine ⟨rfl,?_⟩
  intro j hj
  have hw : window J x j = window J z j := by
    cases j with
    | zero => exact h 0 (by omega)
    | succ k =>
      rw [← invert r (window J x) k,← invert r (window J z) k,
          h (k+1) (by omega),h k (by omega)]
  simpa [window,hj] using hw

/-- In the absence of further innovations the impact and next increment
identify the second lag, provided there is a next in-window period. -/
theorem identifyBoth {r d s f a b : ℝ} {J : ℕ} (hJ : 1 ≤ J) (ha : a ≠ 0)
    (hne : response r (window J (response d (impulse a))) J ≠ 0)
    (h : ∀ k ≤ J+1, response r (window J (response d (impulse a))) k =
      response s (window J (response f (impulse b))) k) :
    r = s ∧ d = f ∧ a = b := by
  obtain ⟨hr,hh⟩ := identifiedThroughCutoff _ _ _ _ _ hne h
  have hab : a = b := hh 0 (by omega)
  subst b
  have hd := hh 1 hJ
  rw [singleImpulse,singleImpulse,pow_one,pow_one] at hd
  exact ⟨hr,mul_right_cancel₀ ha hd,rfl⟩

end
end CausalEconometrics.DynamicDID
