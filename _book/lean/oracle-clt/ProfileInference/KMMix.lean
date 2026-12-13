import ProfileInference.KMAssociation

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

variable {P : Measure ℝ} [IsProbabilityMeasure P] {w s : ℝ → Bool → ℝ}

theorem covariance (a : Increasing w) (b : Decreasing s)
    (i : ∀ u, Integrable (fun x => w x u) P)
    (j : ∀ u, Integrable (fun x => s x u) P)
    (k : ∀ u, Integrable (fun x => w x u*s x u) P) :
    avg P (fun x u => w x u*s x u) ≤ avg P w * avg P s := by
  have f := opposed (i false) (j false) (k false) (a.1 false) (b.1 false)
  have g := opposed (i true) (j true) (k true) (a.1 true) (b.1 true)
  have c := sub_nonneg.mpr (integral_mono (i false) (i true) a.2)
  have d := sub_nonneg.mpr (integral_mono (j true) (j false) b.2)
  unfold avg
  nlinarith [mul_nonneg c d]

theorem avgPos (h : UnitRange w) (i : ∀ u, Integrable (fun x => w x u) P) :
    0 < avg P w := by
  have e (u) : 0 < ∫ x, w x u ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (h x u).1.le) (i u)]
    have eq : Function.support (fun x => w x u) = Set.univ :=
      Set.eq_univ_of_forall fun x => (h x u).1.ne'
    rw [eq,measure_univ]; norm_num
  exact half_pos (add_pos (e false) (e true))

theorem productUnit (h : UnitRange w) (j : UnitRange s) :
    UnitRange (fun x u => w x u*s x u) :=
  fun x u => ⟨mul_pos (h x u).1 (j x u).1,
    (mul_le_of_le_one_left (j x u).1.le (h x u).2).trans (j x u).2⟩

theorem lower (P : Measure ℝ) [IsProbabilityMeasure P] (a : Increasing w)
    (b : Decreasing s) (h : UnitRange w) (r : UnitRange s) :
    meanUnder P w s ≤ avg P s := by
  have i (u) := unitInt (P := P) (f := w) (b := u) (a.1 u).measurable h
  have j (u) := unitInt (P := P) (f := s) (b := u) (b.1 u).measurable r
  have k (u) := unitInt (P := P) (b := u) ((a.1 u).measurable.mul (b.1 u).measurable)
    (productUnit h r)
  rw [meanUnder,div_le_iff₀ (avgPos h i),mul_comm (avg P s)]
  exact covariance a b i j k

theorem higher (P : Measure ℝ) [IsProbabilityMeasure P] (a : Decreasing w)
    (b : Decreasing s) (h : UnitRange w) (r : UnitRange s) :
    avg P s ≤ meanUnder P w s := by
  have i (u) := unitInt (P := P) (f := w) (b := u) (a.1 u).measurable h
  have j (u) := unitInt (P := P) (f := s) (b := u) (b.1 u).measurable r
  have k (u) := unitInt (P := P) (b := u) ((a.1 u).measurable.mul (b.1 u).measurable)
    (productUnit h r)
  have inc : Increasing (fun x u => -w x u) :=
    ⟨fun u _ _ h => neg_le_neg (a.1 u h),fun x => neg_le_neg (a.2 x)⟩
  have l := covariance inc b (fun u => (i u).neg) j
    (fun u => by simp_rw [neg_mul]; exact (k u).neg)
  rw [meanUnder,le_div_iff₀ (avgPos h i)]
  simp only [avg,neg_mul,integral_neg] at l ⊢
  linarith

end
end CausalEconometrics.KM
