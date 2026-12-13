import ProfileInference.EntropyExistence

namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {p a v : I → ℝ} {b : J → ℝ}

def Feasible (x : I → J → ℝ) (a p v : I → ℝ) :=
  (∀ i, 0 ≤ v i) ∧ (∀ i, a i = 1 → v i = 0) ∧
    columns x v = columns x (treatedMass a p)

/-- A zero weight contributes zero. The intercept fixes the total mass. -/
def loss (p v : I → ℝ) := ∑ i, v i * Real.log (v i / p i)

theorem Feasible.total (one : IPWRA.Includes x 1) (hv : Feasible x a p v) :
    ∑ i, v i = share a p := by
  obtain ⟨c,hc⟩ := one
  have eq : ∑ i, v i * predictor x c i = ∑ i, treatedMass a p i * predictor x c i := by
    rw [IPWRA.pairing,IPWRA.pairing,hv.2.2]
  simpa [hc,share] using eq

/-- With constant base mass, normalizing both vectors changes the
criterion by a positive scaling and a constant on the feasible set. -/
theorem normalizedLoss {q u m : ℝ} (hq : 0 < q) (hu : 0 < u) (hm : 0 < m)
    (total : ∑ i, v i = m) :
    loss (fun _ => q) v =
      m * (loss (fun _ => u) (fun i => v i / m) + Real.log (m*u/q)) := by
  have row (z : ℝ) : z * Real.log (z / q) =
      m * (z / m * Real.log (z / m / u)) + z * Real.log (m*u/q) := by
    by_cases hz : z = 0
    · simp [hz]
    rw [Real.log_div hz hq.ne',Real.log_div (div_ne_zero hz hm.ne') hu.ne',
      Real.log_div hz hm.ne',Real.log_div (mul_pos hm hu).ne' hq.ne',
      Real.log_mul hm.ne' hu.ne',← mul_assoc,mul_div_cancel₀ _ hm.ne']
    ring
  unfold loss
  simp only [row,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,total,mul_add]

theorem strictTangent {u z t : ℝ} (hu : 0 < u) (hz : 0 ≤ z) (ne : z ≠ u * Real.exp t) :
    z * t + z - u * Real.exp t < z * Real.log (z / u) := by
  rcases hz.eq_or_lt with h|h
  · subst z
    simpa using mul_pos hu (Real.exp_pos t)
  have hw := mul_pos hu (Real.exp_pos t)
  have lt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hw h)
    (fun eq => ne ((div_eq_one_iff_eq h.ne').mp eq).symm)) h
  rw [Real.log_div hw.ne' h.ne',Real.log_mul hu.ne' (Real.exp_pos _).ne',
    Real.log_exp,mul_sub z (_ / z),mul_div_cancel₀ _ h.ne'] at lt
  rw [Real.log_div h.ne' hu.ne']
  linarith

theorem strictMinimum (hp : ∀ i, 0 < p i) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (one : IPWRA.Includes x 1) (root : moments x a (p,b) = 0) (hv : Feasible x a p v)
    (ne : v ≠ controlMass x a p b) : loss p (controlMass x a p b) < loss p v := by
  let w := controlMass x a p b
  have same : columns x v = columns x w := hv.2.2.trans ((momentsIff _ _ _ _).mp root).symm
  have equal (d) : ∑ i, v i * predictor x d i = ∑ i, w i * predictor x d i := by
    rw [IPWRA.pairing,IPWRA.pairing,same]
  obtain ⟨c,hc⟩ := one
  have mass : ∑ i, v i = ∑ i, w i := by simpa [hc] using equal c
  have termEq (i) : w i * Real.log (w i / p i) = w i * predictor x b i := by
    rcases ha i with h|h
    · simp [w,controlMass,h,odds,mul_div_cancel_left₀ _ (hp i).ne']
    · simp [w,controlMass,h]
  have lt (i) (hi : v i ≠ w i) :
      v i * predictor x b i + v i - w i < v i * Real.log (v i / p i) := by
    rcases ha i with h|h
    · have eq : w i = p i * Real.exp (predictor x b i) := by simp [w,controlMass,odds,h]
      rw [eq] at hi ⊢
      exact strictTangent (hp i) (hv.1 i) hi
    · exact (hi (by simp [w,controlMass,h,hv.2.1 i h])).elim
  have sum : ∑ i, (v i * predictor x b i + v i - w i) < loss p v := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : v i = w i
      · simp only [h,termEq,add_sub_cancel_right,le_refl]
      exact (lt i h).le
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,Finset.mem_univ _,lt i hi⟩
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,mass,add_sub_cancel_right,equal] at sum
  change loss p w < _
  simpa only [loss,termEq] using sum

/-- Strict feasibility and an intercept suffice, even with redundant columns. -/
theorem uniqueMinimum (hp : ∀ i, 0 < p i) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (one : IPWRA.Includes x 1) (cert : StrictBalance x a p) :
    ∃! w, Feasible x a p w ∧ ∀ v, Feasible x a p v → loss p w ≤ loss p v := by
  obtain ⟨b,hb⟩ := (finiteBalanceIff x hp ha).mpr cert
  have fit : Feasible x a p (controlMass x a p b) := by
    refine ⟨?_,fun i hi => by simp [controlMass,hi],(momentsIff _ _ _ _).mp hb⟩
    intro i
    rcases ha i with hi|hi
    · simpa [controlMass,hi,odds] using (mul_pos (hp i) (Real.exp_pos (predictor x b i))).le
    · simp [controlMass,hi]
  refine ⟨_,⟨fit,fun v hv => ?_⟩,fun v hv => ?_⟩
  · by_cases he : v = controlMass x a p b
    · rw [he]
    exact (strictMinimum hp ha one hb hv he).le
  by_contra he
  exact (strictMinimum hp ha one hb hv.1 he).not_ge (hv.2 _ fit)

end
end CausalEconometrics.Entropy
