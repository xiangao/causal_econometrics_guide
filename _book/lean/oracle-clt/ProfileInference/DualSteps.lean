import ProfileInference.Descent

namespace CausalEconometrics.Regression.DualSteps
open ProfileInference ProfileInference.Quantile Descent
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K]

def Box (τ : ℝ) (w d : I → ℝ) :=
  ∀ i, -τ*w i ≤ d i ∧ d i ≤ (1-τ)*w i

def corner (x : I → K → ℝ) (y w : I → ℝ) (τ : ℝ) (b : K → ℝ) (i : I) :=
  if y i < predictor x b i then (1-τ)*w i else -τ*w i

def line (d v : I → ℝ) (t : ℝ) (i : I) := d i + t * (v i - d i)

def energy (x : I → K → ℝ) (d : I → ℝ) := ∑ j, (columns x d j)^2

def radius (y w : I → ℝ) := ∑ i, w i * |y i|

def cost (x : I → K → ℝ) (y w : I → ℝ) (M : ℝ) (d : I → ℝ) :=
  radius y w + (∑ i, d i * y i) + M * energy x d

def curvature (x : I → K → ℝ) (w : I → ℝ) (M : ℝ) :=
  M * ∑ j, (∑ i, |x i j| * w i)^2

def coeff (x : I → K → ℝ) (M : ℝ) (d : I → ℝ) (j : K) :=
  -2*M*columns x d j

def gap (x : I → K → ℝ) (y w : I → ℝ) (τ M : ℝ) (d : I → ℝ) :=
  objective x y τ w (coeff x M d) + ∑ i, d i * y i

variable {x : I → K → ℝ} {y w d v : I → ℝ} {τ M t : ℝ}

omit [Fintype I] in
theorem Box.line (hd : Box τ w d) (hv : Box τ w v) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Box τ w (DualSteps.line d v t) := by
  intro i
  unfold DualSteps.line
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hd i).1 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left (hv i).1 lo]
  · linarith [mul_le_mul_of_nonneg_left (hd i).2 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left (hv i).2 lo]

omit [Fintype I] in
theorem cornerBox (x : I → K → ℝ) (y : I → ℝ) (nn : ∀ i, 0 ≤ w i) (τ : ℝ) (b : K → ℝ) :
    Box τ w (corner x y w τ b) := by
  intro i
  unfold corner
  split <;> constructor <;> linarith [nn i]

theorem cornerValue (x : I → K → ℝ) (y w : I → ℝ) (τ : ℝ) (b : K → ℝ) :
    objective x y τ w b =
      ∑ i, corner x y w τ b i * (predictor x b i - y i) := by
  apply Finset.sum_congr rfl
  intro i _
  unfold corner loss
  split
  · rename_i h
    rw [max_eq_right (sub_nonneg.mpr h.le)]
    ring
  · rename_i h
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    ring

theorem energyNN (x : I → K → ℝ) (d : I → ℝ) : 0 ≤ energy x d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem curvatureNN (x : I → K → ℝ) (w : I → ℝ) (mp : 0 ≤ M) :
    0 ≤ curvature x w M :=
  mul_nonneg mp (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energyBound (x : I → K → ℝ) (hd : Box τ w d) (hv : Box τ w v) (mp : 0 ≤ M) :
    M * energy x (v-d) ≤ curvature x w M := by
  apply mul_le_mul_of_nonneg_left _ mp
  apply Finset.sum_le_sum
  intro j _
  have le : |columns x (v-d) j| ≤ ∑ i, |x i j| * w i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,Pi.sub_apply]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith [(hd i).1,(hd i).2,(hv i).1,(hv i).2]
  exact sq_le_sq.mpr (le.trans (le_abs_self _))

theorem pair (x : I → K → ℝ) (M : ℝ) (d v : I → ℝ) :
    ∑ i, v i * predictor x (coeff x M d) i =
      ∑ j, (-2*M*columns x d j) * columns x v j := by
  simp only [coeff,predictor,columns,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem energyLine (x : I → K → ℝ) (M : ℝ) (d v : I → ℝ) (t : ℝ) :
    M * energy x (line d v t) =
      M * energy x d - t * (∑ i, (v-d) i * predictor x (coeff x M d) i) +
        t^2 * (M * energy x (v-d)) := by
  have eq (j) : columns x (line d v t) j = columns x d j + t * columns x (v-d) j := by
    simp only [line,columns,Pi.sub_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm t]
  rw [pair]
  simp only [energy,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [eq]
  ring

theorem costLine (x : I → K → ℝ) (y w : I → ℝ) (τ M : ℝ) (d : I → ℝ) (t : ℝ) :
    let v := corner x y w τ (coeff x M d)
    cost x y w M (line d v t) =
      cost x y w M d - t * (gap x y w τ M d + 2*M*energy x d) +
        t^2 * (M * energy x (v-d)) := by
  intro v
  have eq : ∑ i, line d v t i * y i =
      (∑ i, d i * y i) + t * ((∑ i, v i * y i) - ∑ i, d i * y i) := by
    simp only [line,add_mul,mul_assoc,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have dot : ∑ i, d i * predictor x (coeff x M d) i = -2*M*energy x d := by
    rw [pair,energy,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [cost,cost,energyLine,eq,gap,cornerValue]
  simp only [Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib,dot]
  unfold v
  ring

/-- A step toward the rowwise corner reduces the penalized dual
objective whenever the one-sided gap check fails. -/
theorem costUpper (hd : Box τ w d) (nn : ∀ i, 0 ≤ w i) (mp : 0 ≤ M) (tp : 0 ≤ t) :
    cost x y w M (line d (corner x y w τ (coeff x M d)) t) ≤
      cost x y w M d - t * gap x y w τ M d + t^2 * curvature x w M := by
  rw [costLine]
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    (energyBound x hd (cornerBox _ _ nn _ _) mp) (sq_nonneg _))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (energyNN _ _))) tp) _

end
end CausalEconometrics.Regression.DualSteps
