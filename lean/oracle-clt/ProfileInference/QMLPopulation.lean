import ProfileInference.QMLVariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I T Θ : Type} [Fintype I] [Fintype T]

abbrev Gram (I : Type) := I → I → ℝ
def cross (G : Gram I) (a b : I → ℝ) := ∑ i, ∑ j, a i * b j * G i j

theorem expand (G : Gram I) (a b : I → ℝ) :
    cross G b b = cross G a a + cross G a (b-a) +
      cross G (b-a) a + cross G (b-a) (b-a) := by
  simp only [cross,Pi.sub_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem symmetric (G : Gram I) (h : ∀ i j, G i j = G j i) (a b : I → ℝ) :
    cross G a b = cross G b a := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]; ring

/-- One row per stratum and date. The feature vector includes masked outcomes,
covariates and stratum indicators. Each residual is a linear form on these
features with current outcome coefficient one in its own stratum. -/
structure Design (Θ I T : Type) where
  flag : T → I
  row : Θ → T → I → ℝ
  variance : Θ → T → ℝ
  pos : ∀ θ t, 0 < variance θ t

namespace Design
variable (D : Design Θ I T) (G : Gram I) (θ : Θ)

def loss (b : Θ) (H : Gram I) :=
  ∑ t, score (H (D.flag t) (D.flag t)) (D.variance b t)
    (cross H (D.row b t) (D.row b t))

def excess (b : Θ) (t : T) :=
  cross G (D.row b t - D.row θ t) (D.row b t - D.row θ t)

structure Valid : Prop where
  mass : ∀ t, 0 < G (D.flag t) (D.flag t)
  symm : ∀ i j, G i j = G j i
  psd : ∀ a, 0 ≤ cross G a a
  scale : ∀ t, cross G (D.row θ t) (D.row θ t) =
    G (D.flag t) (D.flag t) * D.variance θ t
  orthogonal : ∀ b t, cross G (D.row θ t) (D.row b t - D.row θ t) = 0

variable {D G θ}

omit [Fintype T] in
theorem residual (h : D.Valid G θ) (b : Θ) (t : T) :
    cross G (D.row b t) (D.row b t) =
      G (D.flag t) (D.flag t) * D.variance θ t + D.excess G θ b t := by
  rw [expand G (D.row θ t),symmetric G h.symm (_ - _) (D.row θ t),
      h.scale,h.orthogonal]
  simp [excess]

theorem optimal (h : D.Valid G θ) (b : Θ) : D.loss θ G ≤ D.loss b G := by
  apply sum_le_sum
  intro t _
  rw [h.scale,residual h b]
  exact scoreMin (h.mass t) (D.pos θ t) (D.pos b t)
    (le_add_of_nonneg_right (h.psd _))

theorem equality (h : D.Valid G θ) {b : Θ} (he : D.loss b G ≤ D.loss θ G) :
    ∀ t, D.variance θ t = D.variance b t ∧ D.excess G θ b t = 0 := by
  have hle : ∀ t ∈ (univ : Finset T),
      score (G (D.flag t) (D.flag t)) (D.variance θ t)
        (cross G (D.row θ t) (D.row θ t)) ≤
      score (G (D.flag t) (D.flag t)) (D.variance b t)
        (cross G (D.row b t) (D.row b t)) := by
    intro t _
    rw [h.scale,residual h b]
    exact scoreMin (h.mass t) (D.pos θ t) (D.pos b t)
      (le_add_of_nonneg_right (h.psd _))
  intro t
  have e := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (optimal h b) he) t (mem_univ t)
  rw [h.scale,residual h b] at e
  obtain ⟨hv,hs⟩ := identifies (h.mass t) (D.pos θ t) (D.pos b t)
    (le_add_of_nonneg_right (show 0 ≤ D.excess G θ b t from h.psd _)) e.ge
  exact ⟨hv,by linarith⟩

end Design

end
end CausalEconometrics.EventQML
