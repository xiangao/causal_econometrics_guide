import OracleCLT

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

/-- Canonical negative log likelihood per observation, up to terms
independent of the index. We also use it for fractional cell means. -/
structure Family where
  cumulant : ℝ → ℝ
  mean : ℝ → ℝ
  derivative : ∀ z, HasDerivAt cumulant (mean z) z
  inc : StrictMono mean

def poisson : Family := ⟨exp,exp,Real.hasDerivAt_exp,Real.exp_strictMono⟩

def logistic (z : ℝ) := exp z / (1 + exp z)

theorem logisticRange (z : ℝ) : 0 < logistic z ∧ logistic z < 1 := by
  unfold logistic
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem logisticInc : StrictMono logistic := by
  intro x y h
  unfold logistic
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [exp_lt_exp.mpr h]

def bernoulli : Family where
  cumulant z := log (1 + exp z)
  mean := logistic
  derivative z := ((Real.hasDerivAt_exp z).const_add 1).log (by dsimp; positivity)
  inc := logisticInc

def logit (p : ℝ) := log (p / (1-p))

theorem logisticLogit {p : ℝ} (hp : 0 < p) (hl : p < 1) : logistic (logit p) = p := by
  have h : 0 < 1-p := by linarith
  unfold logistic logit
  rw [exp_log (by positivity)]
  field_simp
  ring

theorem logitLogistic (z : ℝ) : logit (logistic z) = z :=
  logisticInc.injective (logisticLogit (logisticRange z).1 (logisticRange z).2)

namespace Family

def loss (L : Family) (y z : ℝ) := L.cumulant z - y*z

theorem slope (L : Family) (y z : ℝ) : HasDerivAt (L.loss y) (L.mean z - y) z := by
  have h := (L.derivative z).sub ((hasDerivAt_id' z).const_mul y)
  rw [mul_one] at h
  exact h

theorem tangent (L : Family) (y z w : ℝ) :
    (L.mean z - y)*(w-z) ≤ L.loss y w - L.loss y z := by
  have hc : Continuous (L.loss y) := continuous_iff_continuousAt.mpr
    fun x => (L.slope y x).continuousAt
  rcases lt_trichotomy z w with h|h|h
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ (fun x => L.mean x-y)
      h hc.continuousOn (fun x _ => L.slope y x)
    exact (le_div_iff₀ (sub_pos.mpr h)).mp (he ▸ sub_le_sub (L.inc hu.1).le le_rfl)
  · simp [h]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ (fun x => L.mean x-y)
    h hc.continuousOn (fun x _ => L.slope y x)
  have k : (L.loss y z - L.loss y w)/(z-w) ≤ L.mean z - y :=
    he ▸ sub_le_sub (L.inc hu.2).le le_rfl
  linarith [(div_le_iff₀ (sub_pos.mpr h)).mp k]

theorem cellMinimum (L : Family) (y z : ℝ) :
    (∀ w, L.loss y z ≤ L.loss y w) ↔ L.mean z = y := by
  constructor
  · intro h
    have hm : IsMinOn (L.loss y) Set.univ z := fun w _ => h w
    exact sub_eq_zero.mp ((hm.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (L.slope y z))
  intro e w
  have h := L.tangent y z w
  rw [e,sub_self,zero_mul] at h
  exact sub_nonneg.mp h

end Family

end
end CausalEconometrics.NonlinearDID
