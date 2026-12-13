import ProfileInference.DIDTime

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

variable {I : Type} [Fintype I]

def matchesX (x p q : I → ℝ) :=
  ∀ f : I → ℝ, Affine x f → (∑ i, q i * f i) = ∑ i, p i * f i

theorem reproduce {x p q : I → ℝ} (h : ∑ i, q i = ∑ i, p i)
    (k : ∑ i, q i*x i = ∑ i, p i*x i) : matchesX x p q := by
  rintro f ⟨a,b,hf⟩
  simp_rw [hf,mul_add,mul_left_comm _ b,sum_add_distrib,← sum_mul,← mul_sum,h,k]

def average (s : Finset I) (x : I → ℝ) := (∑ i ∈ s, x i) / s.card

def scatter (s : Finset I) (x : I → ℝ) := ∑ i ∈ s, (x i - average s x)^2

omit [Fintype I] in
theorem centeredSum {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    ∑ i ∈ s, (x i - average s x) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,average,mul_div_cancel₀ _ (by
    exact_mod_cast (card_pos.mpr hs).ne' : (s.card : ℝ) ≠ 0),sub_self]

/-- The affine prediction weights are defined before restricting
them to the units still eligible for comparison. -/
def lever (s : Finset I) (x : I → ℝ) (m : ℝ) (i : I) :=
  1 / (s.card : ℝ) + ((m - average s x) / scatter s x) * (x i - average s x)

omit [Fintype I] in
theorem leverAffine (s : Finset I) (x : I → ℝ) (m : ℝ) : Affine x (lever s x m) := by
  let b := (m-average s x) / scatter s x
  exact ⟨1 / (s.card : ℝ) - b*average s x,b,fun i => by unfold lever b; ring⟩

omit [Fintype I] in
theorem leverMass {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (m : ℝ) :
    ∑ i ∈ s, lever s x m i = 1 := by
  unfold lever
  rw [sum_add_distrib,← mul_sum,centeredSum hs,mul_zero,add_zero,sum_const,nsmul_eq_mul,
    mul_one_div,div_self (by exact_mod_cast (card_pos.mpr hs).ne' : (s.card : ℝ) ≠ 0)]

omit [Fintype I] in
theorem leverMoment {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (m : ℝ)
    (span : scatter s x ≠ 0 ∨ m = average s x) :
    ∑ i ∈ s, lever s x m i * x i = m := by
  have h : ∑ i ∈ s, (x i - average s x)*x i = scatter s x := by
    calc
      _ = ∑ i ∈ s, ((x i - average s x)^2 + average s x * (x i - average s x)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,centeredSum hs,mul_zero,add_zero,scatter]
  simp only [lever,add_mul,mul_assoc,sum_add_distrib,← mul_sum,h]
  rw [one_div,inv_mul_eq_div,← average]
  rcases span with e | e
  · rw [div_mul_cancel₀ _ e,add_sub_cancel]
  simp [e]

def pool (g : I → ℕ) (keep : ℕ → Bool) := univ.filter (fun i => keep (g i))

theorem restrictedSum (g : I → ℕ) (keep : ℕ → Bool) (w : I → ℝ) :
    ∑ i, only g keep w i = ∑ i ∈ pool g keep, w i := by
  simp [only,pool,sum_filter]

theorem leverMatches {g : I → ℕ} {keep : ℕ → Bool} {p x : I → ℝ}
    (hp : ∑ i, p i = 1) (hs : (pool g keep).Nonempty)
    (span : scatter (pool g keep) x ≠ 0 ∨ ∑ i, p i*x i = average (pool g keep) x) :
    matchesX x p (only g keep (lever (pool g keep) x (∑ i, p i*x i))) := by
  apply reproduce
  · rw [restrictedSum,leverMass hs,hp]
  simpa [only,pool,sum_filter,ite_mul] using leverMoment hs x (∑ i, p i*x i) span

def share (g : I → ℕ) (c : ℕ) :=
  only g (fun a => decide (a = c)) (fun _ => 1 / ((pool g (fun a => decide (a = c))).card : ℝ))

theorem shareMass {g : I → ℕ} {c : ℕ} (h : ∃ i, g i = c) :
    ∑ i, share g c i = 1 := by
  have hs : (pool g (fun a => decide (a = c))).Nonempty := by
    obtain ⟨i,e⟩ := h
    exact ⟨i,by simp [pool,e]⟩
  rw [share,restrictedSum,sum_const,nsmul_eq_mul,mul_one_div,
    div_self (by exact_mod_cast (card_pos.mpr hs).ne' :
      ((pool g (fun a => decide (a = c))).card : ℝ) ≠ 0)]

end
end CausalEconometrics.ETWFE
