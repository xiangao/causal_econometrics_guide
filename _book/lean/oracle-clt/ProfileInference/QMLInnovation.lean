import ProfileInference.QMLConsistency

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I T Θ : Type} [Fintype I] [DecidableEq I]

/-- In coordinates consisting of a stratum indicator, predetermined
features and orthogonal innovations, a change of prediction uses none
of the current innovation. All vectors are zero off the relevant stratum. -/
structure Innovations (D : Design Θ I T) (G : Gram I) (θ : Θ) where
  coord : T → I
  sd : T → ℝ
  scale : ∀ t, D.variance θ t = sd t ^ 2
  truth : ∀ t i, D.row θ t i = if i = coord t then sd t else 0
  same : ∀ b t, D.row b t (coord t) = sd t
  unit : ∀ t, G (coord t) (coord t) = G (D.flag t) (D.flag t)
  orth : ∀ t j, j ≠ coord t → G (coord t) j = 0

variable {D : Design Θ I T} {G : Gram I} {θ : Θ}

theorem innovationProduct (H : Innovations D G θ) (t : T) (a : I → ℝ) :
    cross G (D.row θ t) a = H.sd t * a (H.coord t) * G (D.flag t) (D.flag t) := by
  classical
  unfold cross
  rw [sum_eq_single (H.coord t)]
  · rw [sum_eq_single (H.coord t)]
    · rw [H.same,H.unit]
    · intro j _ hj
      rw [H.orth t j hj,mul_zero]
    · simp
  · intro i _ hi
    simp [H.truth,hi]
  · simp

theorem innovationValidity (H : Innovations D G θ)
    (mass : ∀ t, 0 < G (D.flag t) (D.flag t))
    (symm : ∀ i j, G i j = G j i)
    (psd : ∀ a, 0 ≤ cross G a a) : D.Valid G θ where
  mass := mass
  symm := symm
  psd := psd
  scale t := by rw [innovationProduct H,H.same,H.scale]; ring
  orthogonal b t := by rw [innovationProduct H,Pi.sub_apply,H.same,H.same]; ring

omit [DecidableEq I] in
theorem rescale {n : ℕ} (hn : 0 < n) (f : Θ → ℝ) (a b : Θ) :
    f a / n ≤ f b / n ↔ f a ≤ f b :=
  div_le_div_iff_of_pos_right (by exact_mod_cast hn)

end
end CausalEconometrics.EventQML
