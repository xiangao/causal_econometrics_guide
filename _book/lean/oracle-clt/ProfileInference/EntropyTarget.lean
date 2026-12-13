import ProfileInference.EntropyVariance

namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
open IPWRA (pairing CellMeans Includes)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {a p y : I → ℝ}

/-- With an intercept and exact balance, the interacted regression and
the weighted difference of means give the same point estimate. -/
theorem Model.weighted (h : Model x a p) (y : I → ℝ) :
    effect x a y p = ((∑ i, treatedMass a p i * y i) -
      ∑ i, controlMass x a p (tilt x a p) i * y i) / share a p := by
  have t := (h.treated.center y).self_of_nhds
  have c := ((h.controls h.localFit.1 rfl).center y).self_of_nhds
  simp only [row,zeroWeight,← mul_assoc,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at t c
  have bal : ∑ i, treatedMass a p i * m x (1-a) y (tilt x a) p i =
      ∑ i, controlMass x a p (tilt x a p) i * m x (1-a) y (tilt x a) p i := by
    unfold m IPWRA.prediction
    rw [pairing,← h.balance (B := tilt x a) rfl,controlWeight,← pairing]
  rw [effect,average,id_eq]
  simp only [gap,mul_sub,Finset.sum_sub_distrib,bal]
  simp only [w,Pi.sub_apply,Pi.one_apply,← mul_assoc] at c
  simp only [treatedMass,controlMass,t,c]

variable {H : Type*} [Fintype H] [DecidableEq H] {f : I → H} {z : H → J → ℝ} {m₀ : H → ℝ}

def target (f : I → H) (a y : I → ℝ) (m₀ : H → ℝ) (p : I → ℝ) :=
  (∑ i, treatedMass a p i * (y i - m₀ (f i))) / share a p

/-- Correct log odds expressed through the joint profile masses. -/
def LogOdds (f : I → H) (z : H → J → ℝ) (a p : I → ℝ) :=
  ∃ b, ∀ u, Bootstrap.total (Bootstrap.selected f (1-a) u) p * odds z b u =
    Bootstrap.total (Bootstrap.selected f a u) p

theorem Model.reweight (h : Model (z ∘ f) a p) (correct : LogOdds f z a p) (g : H → ℝ) :
    ∑ i, controlMass (z ∘ f) a p (tilt (z ∘ f) a p) i * g (f i) =
      ∑ i, treatedMass a p i * g (f i) := by
  obtain ⟨b,hb⟩ := correct
  have all (l : H → ℝ) : ∑ i, controlMass (z ∘ f) a p b i * l (f i) =
      ∑ i, treatedMass a p i * l (f i) := by
    change (∑ i, p i * (1-a) i * odds z b (f i) * l (f i)) =
      ∑ i, p i * a i * l (f i)
    have eq := regroup f (1-a) p (fun u _ => odds z b u * l u)
    rw [regroup f a p (fun u _ => l u)]
    simp only [← mul_assoc,← Finset.sum_mul] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul]
    exact congrArg (· * l u) (hb u)
  have root : moments (z ∘ f) a (p,b) = 0 := by
    funext j
    refine Eq.trans ?_ (sub_eq_zero.mpr (all (fun u => z u j)))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [controlMass,treatedMass,Function.comp_apply]
    ring
  have fit := h.localFit.2.self_of_nhds
  rw [← uniqueTilt h.positive h.binary fit.1 fit.2 root]
  exact all g

theorem Model.identify (h : Model (z ∘ f) a p) (means : CellMeans f (1-a) y p m₀)
    (correct : Includes z m₀ ∨ LogOdds f z a p) :
    effect (z ∘ f) a y p = target f a y m₀ p := by
  let b := tilt (z ∘ f) a p
  have zero : ∑ i, controlMass (z ∘ f) a p b i * y i =
      ∑ i, controlMass (z ∘ f) a p b i * m₀ (f i) := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (means.test (odds z b))
    apply Finset.sum_congr rfl
    intro i _
    simp only [controlMass,Pi.sub_apply,Pi.one_apply,odds,predictor,Function.comp_apply]
    ring
  have bal : ∑ i, controlMass (z ∘ f) a p b i * m₀ (f i) =
      ∑ i, treatedMass a p i * m₀ (f i) := by
    rcases correct with ⟨c,rfl⟩|truth
    · change (∑ i, controlMass (z ∘ f) a p b i * predictor (z ∘ f) c i) =
        ∑ i, treatedMass a p i * predictor (z ∘ f) c i
      rw [pairing,pairing,← h.balance (B := tilt (z ∘ f) a) rfl,controlWeight]
    · exact h.reweight truth m₀
  rw [h.weighted,target]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [show tilt (z ∘ f) a p = b from rfl,zero,bal]

end
end CausalEconometrics.Entropy
