import ProfileInference.EntropyFit

open Filter
namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {p r : I → ℝ}

/-- The additive constant makes the criterion dominate r times the
absolute predictor without changing its derivative. -/
def term (r t : ℝ) := Real.exp t - r * t + 2*r*|Real.log (2*r)|

theorem termLower {u : ℝ} (hu : 0 < u) (t : ℝ) : u * |t| ≤ term u t := by
  unfold term
  rcases le_total t 0 with ht|ht
  · rw [abs_of_nonpos ht]
    linarith [Real.exp_pos t,mul_nonneg (by positivity : 0 ≤ 2*u) (abs_nonneg (Real.log (2*u)))]
  rw [abs_of_nonneg ht]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - Real.log (2*u)))
    (by positivity : 0 ≤ 2*u)
  rw [Real.exp_sub,Real.exp_log (by positivity),div_mul_cancel₀ _ (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log (2*u))) (by positivity : 0 ≤ 2*u)]

def dual (p r s : I → ℝ) := ∑ i, p i * term (r i) (s i)

def design (x : I → J → ℝ) : (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun := predictor x
  map_add' b c := by ext i; simp [predictor,add_mul,Finset.sum_add_distrib]
  map_smul' u b := by ext i; simp [predictor,mul_assoc,Finset.mul_sum]

/-- Bound predictors instead of coefficients, so redundant features
do not affect attainment. -/
theorem dualMinimum (x : I → J → ℝ) (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) :
    ∃ b, ∀ c, dual p r (predictor x b) ≤ dual p r (predictor x c) := by
  let S := (design x).range
  let D := dual p r 0
  let M := fun i => D / (p i * r i)
  have box (v : I → ℝ) (small : dual p r v ≤ D) : v ∈ Set.Icc (-M) M := by
    have each (i) : p i * r i * |v i| ≤ p i * term (r i) (v i) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (termLower (hr i) _) (hp i).le
    have bound (i) : |v i| ≤ M i := by
      unfold M
      rw [le_div_iff₀ (mul_pos (hp i) (hr i)),mul_comm]
      refine (each i).trans (le_trans ?_ small)
      exact Finset.single_le_sum (f := fun j => p j * term (r j) (v j))
        (fun j _ => (mul_nonneg (mul_pos (hp j) (hr j)).le (abs_nonneg _)).trans (each j))
        (Finset.mem_univ i)
    exact ⟨fun i => (abs_le.mp (bound i)).1,fun i => (abs_le.mp (bound i)).2⟩
  have compact : IsCompact (Set.Icc (-M) M ∩ (S : Set (I → ℝ))) :=
    isCompact_Icc.inter_right S.isClosed_of_finiteDimensional
  have zero : (0 : I → ℝ) ∈ Set.Icc (-M) M ∩ (S : Set (I → ℝ)) :=
    ⟨box 0 le_rfl,S.zero_mem⟩
  have cont : Continuous (dual p r) := by unfold dual term; fun_prop
  obtain ⟨v,hv,low⟩ := compact.exists_isMinOn ⟨0,zero⟩ cont.continuousOn
  obtain ⟨b,rfl⟩ := (show ∃ b, design x b = v from hv.2)
  refine ⟨b,fun c => ?_⟩
  rcases le_total (dual p r (predictor x c)) D with inside|outside
  · exact low (show predictor x c ∈ Set.Icc (-M) M ∩ (S : Set (I → ℝ)) from
      ⟨box _ inside,c,rfl⟩)
  · exact (low zero).trans outside

theorem expBalance (x : I → J → ℝ) (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) :
    ∃ b, columns x (fun i => p i * odds x b i) = columns x (fun i => p i * r i) := by
  classical
  obtain ⟨b,minimal⟩ := dualMinimum x hp hr
  refine ⟨b,?_⟩
  funext j
  let step := fun t : ℝ => b + t • (Pi.single j (1:ℝ))
  let F := fun t => dual p r (predictor x (step t))
  have localMin : IsLocalMin F 0 := by
    refine Eventually.of_forall fun t => ?_
    change dual p r (predictor x (step 0)) ≤ _
    rw [show step 0 = b by simp [step]]
    exact minimal _
  have df : HasDerivAt F (∑ i, p i * (odds x b i * x i j - r i * x i j)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have path : HasDerivAt (fun t => predictor x (step t) i) (x i j) 0 := by
      have eq : (fun t => predictor x (step t) i) = fun t => predictor x b i + t * x i j := by
        funext t
        simp [step,predictor,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]
      rw [eq]
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (x i j)).const_add (predictor x b i))
    have hi := ((path.exp.sub (path.const_mul (r i))).add_const
      (2*r i*|Real.log (2*r i)|)).const_mul (p i)
    rw [show step 0 = b by simp [step]] at hi
    exact hi
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (localMin.hasDerivAt_eq_zero df)
  unfold columns
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An intercept encodes the desired total mass. -/
theorem finiteTiltIff (x : I → J → ℝ) (hp : ∀ i, 0 < p i) (t : J → ℝ) :
    (∃ b, columns x (fun i => p i * odds x b i) = t) ↔
    ∃ v, (∀ i, 0 < v i) ∧ columns x v = t := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,fun i => mul_pos (hp i) (Real.exp_pos _),rfl⟩
  rintro ⟨v,hv,rfl⟩
  obtain ⟨b,hb⟩ := expBalance x hp (r := fun i => v i / p i) (fun i => div_pos (hv i) (hp i))
  exact ⟨b,by simpa only [mul_div_cancel₀ _ (hp _).ne'] using hb⟩

end
end CausalEconometrics.Entropy
