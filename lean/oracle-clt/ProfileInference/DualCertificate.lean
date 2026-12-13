import ProfileInference.DualSteps

namespace CausalEconometrics.Regression.DualSteps
open ProfileInference ProfileInference.Quantile Descent
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K]
    {x : I → K → ℝ} {y w d : I → ℝ} {τ M ε L : ℝ}

def weight (y w : I → ℝ) (ε : ℝ) := (radius y w + 1) / ε^2

def next (x : I → K → ℝ) (y w : I → ℝ) (τ M ε : ℝ) (d : I → ℝ) :=
  line d (corner x y w τ (coeff x M d)) (step ε (curvature x w M))

def dual (x : I → K → ℝ) (y w : I → ℝ) (τ M ε : ℝ) :=
  run (fun d => gap x y w τ M d ≤ ε) (next x y w τ M ε)
    (budget (cost x y w M 0) (dropSize ε (curvature x w M))) 0

def fit (x : I → K → ℝ) (y w : I → ℝ) (τ ε : ℝ) :=
  let M := weight y w ε
  coeff x M (dual x y w τ M ε)

theorem weightPos (y : I → ℝ) (nn : ∀ i, 0 ≤ w i) (pos : 0 < ε) : 0 < weight y w ε := by
  have h : 0 ≤ radius y w := Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (abs_nonneg _)
  unfold weight
  positivity

omit [Fintype I] in
theorem zeroBox (nn : ∀ i, 0 ≤ w i) (lo : 0 ≤ τ) (hi : τ ≤ 1) : Box τ w 0 :=
  fun i => ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr lo) (nn i),
    mul_nonneg (sub_nonneg.mpr hi) (nn i)⟩

theorem lower (hd : Box τ w d) (nn : ∀ i, 0 ≤ w i) (lo : 0 ≤ τ) (hi : τ ≤ 1) :
    M * energy x d ≤ cost x y w M d := by
  apply le_add_of_nonneg_left
  rw [radius,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have le : |d i| ≤ w i := by
    apply abs_le.mpr
    constructor
    · linarith [(hd i).1,mul_le_mul_of_nonneg_right hi (nn i)]
    · linarith [(hd i).2,mul_nonneg lo (nn i)]
  have bound := mul_le_mul_of_nonneg_right le (abs_nonneg (y i))
  rw [← abs_mul] at bound
  linarith [neg_le_abs (d i * y i)]

theorem startCost (x : I → K → ℝ) (y w : I → ℝ) (M : ℝ) :
    cost x y w M 0 = radius y w := by simp [cost,energy,columns]

theorem stopped (x : I → K → ℝ) (y : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (lo : 0 ≤ τ) (hi : τ ≤ 1) (mp : 0 ≤ M) (pos : 0 < ε) :
    let d := dual x y w τ M ε
    (Box τ w d ∧ cost x y w M d ≤ radius y w) ∧ gap x y w τ M d ≤ ε := by
  have cn := curvatureNN x w mp
  have tp := stepPos pos cn
  have dp := dropPos pos cn
  apply finite (inv := fun d => Box τ w d ∧ cost x y w M d ≤ radius y w)
    (pass := fun d => gap x y w τ M d ≤ ε) (next := next x y w τ M ε)
    dp (cost x y w M) _ _ (x := 0) ⟨zeroBox nn lo hi,(startCost _ _ _ _).le⟩
  · exact fun d h => (mul_nonneg mp (energyNN x d)).trans (lower h.1 nn lo hi)
  · intro d hd bad
    have dec : cost x y w M (next x y w τ M ε d) ≤
        cost x y w M d - dropSize ε (curvature x w M) := by
      apply decrease pos cn
      apply (costUpper (x := x) (y := y) hd.1 nn mp tp.le).trans
      exact add_le_add (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (le_of_not_ge bad) tp.le) _) le_rfl
    exact ⟨⟨hd.1.line (cornerBox _ _ nn _ _) tp.le (stepLe pos cn),
      dec.trans ((sub_le_self _ dp.le).trans hd.2)⟩,dec⟩

/-- The initial cost controls every column of the dual imbalance.
No rank or uniqueness assumption enters this stopping rule. -/
theorem certified (x : I → K → ℝ) (y : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (lo : 0 ≤ τ) (hi : τ ≤ 1) (pos : 0 < ε) :
    Certificate x y τ w (fit x y w τ ε) (dual x y w τ (weight y w ε) ε) ε := by
  let M := weight y w ε
  let d := dual x y w τ M ε
  have mp := weightPos y nn pos
  obtain ⟨⟨box,le⟩,ok⟩ := stopped x y nn lo hi mp.le pos
  refine ⟨box,?_,ok⟩
  intro j
  apply abs_le_of_sq_le_sq _ pos.le
  have one : (columns x d j)^2 ≤ energy x d :=
    Finset.single_le_sum (f := fun k => (columns x d k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have bound : M * energy x d ≤ radius y w := (lower box nn lo hi).trans le
  have id : M * ε^2 = radius y w + 1 := div_mul_cancel₀ _ (by positivity)
  apply one.trans
  apply le_of_mul_le_mul_left _ mp
  exact bound.trans (id.symm ▸ le_add_of_nonneg_right zero_le_one)

theorem checked (x : I → K → ℝ) (y : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (hL : 1 ≤ L) (pos : 0 < ε) :
    Checked x y L w (fit x y w (level L) ε) ε := by
  have hi := (levelInterior hL).le
  exact Or.inr ⟨_,certified x y nn (hi.trans (min_le_left _ _))
    (sub_nonneg.mp (hi.trans (min_le_right _ _))) pos⟩

end
end CausalEconometrics.Regression.DualSteps
