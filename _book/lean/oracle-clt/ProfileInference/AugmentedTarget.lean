import ProfileInference.AugmentedInfluence

namespace CausalEconometrics.AIPW
open Regression
open ProfileInference (prob predictor)
open IPWRA (CellMeans Includes balance prediction target)
noncomputable section

variable {I H J K : Type*} [Fintype I] [Fintype H] [DecidableEq H] [Fintype J] [Fintype K]
    {f : I → H} {a p y : I → ℝ} {e : I → (I → ℝ) → ℝ}
    {z : H → J → ℝ} {x : H → K → ℝ} {m m₁ m₀ s : H → ℝ}

theorem Arm.identify (h : Arm e (x ∘ f) a p) (means : CellMeans f a y p m)
    (pos : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p)
    (shares : ∀ i, e i p = s (f i))
    (correct : (∀ i, e i p = Bootstrap.propensity f a (f i) p) ∨ Includes x m) :
    mean e (x ∘ f) a y p = ∑ i, p i * m (f i) := by
  rw [← sub_eq_zero,mean,← Finset.sum_sub_distrib]
  rcases correct with truth|spec
  · let g := fun u => predictor x (IPWRA.fit unitWeight (x ∘ f) a y p) u - m u
    have bal := sub_eq_zero.mpr (balance f a p pos g).symm
    have zero := means.test (fun u => 1 / Bootstrap.propensity f a u p)
    have sum := congrArg₂ (· + ·) bal zero
    rw [add_zero,← Finset.sum_sub_distrib,← Finset.sum_add_distrib] at sum
    refine Eq.trans ?_ sum
    apply Finset.sum_congr rfl
    intro i _
    simp only [augmented,prediction,g,predictor,Function.comp_apply,truth]
    ring
  · have fitted := means.predict h.ols (s := fun _ => 1) (fun _ => rfl) spec
    refine Eq.trans ?_ (means.test (fun u => 1 / s u))
    apply Finset.sum_congr rfl
    intro i _
    simp only [augmented,prediction,fitted,shares]
    ring

theorem Model.sharesTrue (h : Model (z ∘ f) (x ∘ f) a p)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p)
    (correct : ∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p) :
    (∀ i, fittedProb (z ∘ f) a i p = Bootstrap.propensity f a (f i) p) ∧
    (∀ i, Regression.control (z ∘ f) a i p = Bootstrap.propensity f (1-a) (f i) p) := by
  obtain ⟨d,truth⟩ := correct
  have mass (u) : 0 < Bootstrap.total (Bootstrap.group f u) p := by
    apply (overlap u).trans_le
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (h.positive i).le
    rcases h.binary i with ha|ha <;> by_cases he : f i = u <;> simp [Bootstrap.selected,Bootstrap.group,ha,he]
  have yes := h.toDesign.correct truth mass
  refine ⟨yes,fun i => ?_⟩
  rw [Regression.control,yes,controlShare f a p _ (mass _)]

theorem Model.identify (h : Model (z ∘ f) (x ∘ f) a p)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      0 < Bootstrap.total (Bootstrap.selected f (1-a) u) p)
    (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (correct : (∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p) ∨
      (Includes x m₁ ∧ Includes x m₀)) :
    effect (z ∘ f) (x ∘ f) a y p = target f m₁ m₀ p := by
  let b := logit (z ∘ f) a p
  rw [effect,target]
  simp only [mul_sub,Finset.sum_sub_distrib]
  congr 1
  · apply h.firstArm.identify tr (fun u => (overlap u).1) (s := prob z b) (fun _ => rfl)
    exact correct.imp (fun t => (h.sharesTrue (fun u => (overlap u).1) t).1) And.left
  · apply h.secondArm.identify co (fun u => (overlap u).2)
      (s := fun u => 1 - prob z b u) (fun _ => rfl)
    exact correct.imp (fun t => (h.sharesTrue (fun u => (overlap u).1) t).2) And.right

/-- Correct assignment probabilities remove the change through OLS. -/
theorem outcomeTermZero (x : H → K → ℝ) (y : I → ℝ)
    (pos : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p)
    (truth : ∀ i, e i p = Bootstrap.propensity f a (f i) p) (i : I) :
    outcomeTerm e (x ∘ f) a y p i = 0 := by
  have bal : columns (x ∘ f) (imbalance e a p) = 0 := by
    funext j
    have eq := sub_eq_zero.mpr (balance f a p pos (fun u => x u j)).symm
    rw [← Finset.sum_sub_distrib] at eq
    refine Eq.trans ?_ eq
    apply Finset.sum_congr rfl
    intro k _
    simp only [imbalance,truth,Function.comp_apply]
    ring
  simp [outcomeTerm,directionOLS,bal,predictor]

omit [Fintype J] in
theorem Arm.sensitivityZero (h : Arm e (x ∘ f) a p) (z : H → J → ℝ)
    (means : CellMeans f a y p m) (shares : ∀ i, e i p = s (f i)) (correct : Includes x m) :
    columns (z ∘ f) (sensitivity e (x ∘ f) a y p) = 0 := by
  have fitted := means.predict h.ols (s := fun _ => 1) (fun _ => rfl) correct
  funext j
  refine Eq.trans ?_ (means.test (fun u => z u j * (1 - s u) / s u))
  apply Finset.sum_congr rfl
  intro i _
  simp only [sensitivity,prediction,fitted,shares,Function.comp_apply]
  ring

/-- Correct arm means remove the change through the logistic fit. -/
theorem Model.logitTermZero (h : Model (z ∘ f) (x ∘ f) a p)
    (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (means : Includes x m₁ ∧ Includes x m₀) (i : I) :
    logitTerm (z ∘ f) (x ∘ f) a y p i = 0 := by
  let b := logit (z ∘ f) a p
  have yes := h.firstArm.sensitivityZero z tr (s := prob z b) (fun _ => rfl) means.1
  have no := h.secondArm.sensitivityZero z co (s := fun u => 1 - prob z b u) (fun _ => rfl) means.2
  have eq : columns (z ∘ f) (gradient (z ∘ f) (x ∘ f) a y p) = 0 := by
    funext j
    simp only [columns,gradient,mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (congrFun yes j) (congrFun no j)).trans (zero_add _)
  simp [logitTerm,IPWRA.adjust,eq,predictor]

theorem Model.both (h : Model (z ∘ f) (x ∘ f) a p)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      0 < Bootstrap.total (Bootstrap.selected f (1-a) u) p)
    (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (prop : ∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (means : Includes x m₁ ∧ Includes x m₀) (i : I) :
    influence (z ∘ f) (x ∘ f) a y p i =
      summand (z ∘ f) (x ∘ f) a y p i - effect (z ∘ f) (x ∘ f) a y p := by
  obtain ⟨yes,no⟩ := h.sharesTrue (fun u => (overlap u).1) prop
  rw [influence,slope,h.logitTermZero tr co means,
    outcomeTermZero x y (fun u => (overlap u).1) yes,
    outcomeTermZero x y (fun u => (overlap u).2) no,add_zero,sub_zero,sub_zero]

end
end CausalEconometrics.AIPW
