import ProfileInference.WeightedFit
import ProfileInference.Specification

namespace CausalEconometrics.IPWRA
open Regression ProfileInference
noncomputable section

variable {I H J K : Type*} [Fintype I] [Fintype H] [DecidableEq H] [Fintype J] [Fintype K]
    {f : I → H} {a p y : I → ℝ} {e : I → (I → ℝ) → ℝ}
    {z : H → J → ℝ} {x : H → K → ℝ} {m m₁ m₀ : H → ℝ}

/-- m is the conditional mean in each arm-by-profile cell. -/
def CellMeans (f : I → H) (a y p : I → ℝ) (m : H → ℝ) :=
  ∀ u, ∑ i, p i * Bootstrap.selected f a u i * (y i - m u) = 0

def target (f : I → H) (m₁ m₀ : H → ℝ) (p : I → ℝ) :=
  ∑ i, p i * (m₁ (f i) - m₀ (f i))

def Includes (x : H → K → ℝ) (m : H → ℝ) := ∃ b, predictor x b = m

theorem CellMeans.test (h : CellMeans f a y p m) (g : H → ℝ) :
    ∑ i, p i * a i * ((y i - m (f i)) * g (f i)) = 0 := by
  rw [regroup f a p (fun u i => (y i - m u) * g u)]
  apply Finset.sum_eq_zero
  intro u _
  simp only [← mul_assoc,← Finset.sum_mul,h u,zero_mul]

theorem CellMeans.predict (h : CellMeans f a y p m) (arm : Arm e (x ∘ f) a p)
    {s : H → ℝ} (shares : ∀ i, e i p = s (f i))
    (correct : Includes x m) :
    ∀ i, predictor (x ∘ f) (fit e (x ∘ f) a y p) i = m (f i) := by
  obtain ⟨b,rfl⟩ := correct
  have eq : fit e (x ∘ f) a y p = b := by
    apply (normalIff arm.full b).mpr
    funext j
    refine Eq.trans ?_ (h.test (fun u => x u j / s u))
    apply Finset.sum_congr rfl
    intro i _
    simp only [weight,shares]
    simp only [predictor,Function.comp_apply]
    ring
  rw [eq]
  exact fun _ => rfl

theorem CellMeans.recover (h : CellMeans f a y p m) (arm : Arm e (x ∘ f) a p)
    {s : H → ℝ} (shares : ∀ i, e i p = s (f i))
    (correct : Includes x m) :
    mean e (x ∘ f) a y p = ∑ i, p i * m (f i) :=
  Finset.sum_congr rfl fun i _ => congrArg (p i * ·) (h.predict arm shares correct i)

theorem balance (f : I → H) (a p : I → ℝ)
    (pos : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p) (g : H → ℝ) :
    ∑ i, p i * a i * (g (f i) / Bootstrap.propensity f a (f i) p) =
      ∑ i, p i * g (f i) := by
  have right := regroup f 1 p (fun u _ => g u)
  simp only [Pi.one_apply,mul_one] at right
  rw [right,regroup f a p (fun u _ => g u / Bootstrap.propensity f a u p)]
  apply Finset.sum_congr rfl
  intro u _
  have same : Bootstrap.selected f 1 u = Bootstrap.group f u := by
    funext i
    simp [Bootstrap.selected]
  rw [same,← Finset.sum_mul,← Finset.sum_mul]
  change Bootstrap.total (Bootstrap.selected f a u) p *
    (g u / Bootstrap.propensity f a u p) = Bootstrap.total (Bootstrap.group f u) p * g u
  rw [Bootstrap.propensity,div_div_eq_mul_div,mul_div_cancel₀ _ (pos u).ne',mul_comm]

theorem CellMeans.reweight (h : CellMeans f a y p m) (arm : Arm e (x ∘ f) a p)
    (pos : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p)
    (truth : ∀ i, e i p = Bootstrap.propensity f a (f i) p)
    (intercept : Includes x 1) :
    mean e (x ∘ f) a y p = ∑ i, p i * m (f i) := by
  obtain ⟨c,hc⟩ := intercept
  let b := fit e (x ∘ f) a y p
  let g := fun u => predictor x b u - m u
  have normal := orthogonal (arm.normal y).self_of_nhds c
  have zero := h.test (fun u => 1 / Bootstrap.propensity f a u p)
  rw [← sub_eq_zero,mean,← Finset.sum_sub_distrib]
  have eq : ∑ i, (p i * predictor (x ∘ f) b i - p i * m (f i)) =
      ∑ i, p i * g (f i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub]
    rfl
  rw [eq,← balance f a p pos]
  refine Eq.trans ?_ (show _ - _ = (0:ℝ) from sub_eq_zero.mpr (zero.trans normal.symm))
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have one : predictor (x ∘ f) c i = 1 := congrFun hc (f i)
  rw [one,weight,truth]
  simp only [g,b,predictor,Function.comp_apply]
  ring

/-- The two outcome models can be misspecified when the propensity
model is correct. Conversely, correct arm means suffice for any limit
of the working logistic model satisfying the design assumptions. -/
theorem Model.identify (h : Model (z ∘ f) (x ∘ f) a p)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      0 < Bootstrap.total (Bootstrap.selected f (1-a) u) p)
    (one : Includes x 1) (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (correct : (∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p) ∨
      (Includes x m₁ ∧ Includes x m₀)) :
    effect (z ∘ f) (x ∘ f) a y p = target f m₁ m₀ p := by
  rw [effect,target]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rcases correct with ⟨d,truth⟩|⟨ty,cy⟩
  · have mass (u) : 0 < Bootstrap.total (Bootstrap.group f u) p := by
      apply (overlap u).1.trans_le
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (h.positive i).le
      rcases h.binary i with ha|ha <;> by_cases he : f i = u <;> simp [Bootstrap.selected,Bootstrap.group,ha,he]
    have yes := h.toDesign.correct truth mass
    have no (i) : control (z ∘ f) a i p = Bootstrap.propensity f (1-a) (f i) p := by
      rw [Regression.control,yes,controlShare f a p _ (mass _)]
    rw [tr.reweight h.smokers (fun u => (overlap u).1) yes one,
      co.reweight h.nonsmokers (fun u => (overlap u).2) no one]
  · let b := logit (z ∘ f) a p
    rw [tr.recover h.smokers (s := prob z b) (fun _ => rfl) ty,
      co.recover h.nonsmokers (s := fun u => 1 - prob z b u) (fun _ => rfl) cy]

end
end CausalEconometrics.IPWRA
