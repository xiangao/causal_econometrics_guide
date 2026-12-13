import ProfileInference.QMLPopulation

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I T Θ Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {P : Measure Ω}

def product (x : I → ℝ) : Gram I := fun i j => x i * x j
def linear (a x : I → ℝ) := ∑ i, a i * x i

theorem rankOne (x a b : I → ℝ) :
    cross (product x) a b = linear a x * linear b x := by
  simp only [cross,linear,product,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def population (P : Measure Ω) (X : Ω → I → ℝ) : Gram I :=
  fun i j => ∫ ω, X ω i * X ω j ∂P

theorem crossMoment {X : Ω → I → ℝ}
    (h : ∀ i, MemLp (fun ω => X ω i) 2 P) (a b : I → ℝ) :
    cross (population P X) a b = ∫ ω, linear a (X ω) * linear b (X ω) ∂P := by
  have hi : ∀ i j, Integrable (fun ω => a i * b j * (X ω i * X ω j)) P :=
    fun i j => ((h i).integrable_mul (h j)).const_mul _
  simp_rw [← rankOne,cross,product]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp [population,integral_const_mul]

theorem validMoments {D : Design Θ I T} {θ : Θ} {X : Ω → I → ℝ}
    (h : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (mass : ∀ t, 0 < ∫ ω, (X ω (D.flag t))^2 ∂P)
    (scale : ∀ t, (∫ ω, (linear (D.row θ t) (X ω))^2 ∂P) =
      (∫ ω, (X ω (D.flag t))^2 ∂P) * D.variance θ t)
    (orth : ∀ b t, (∫ ω, linear (D.row θ t) (X ω) *
      linear (D.row b t - D.row θ t) (X ω) ∂P) = 0) :
    D.Valid (population P X) θ where
  mass t := by simpa [population,sq] using mass t
  symm i j := by simp [population,mul_comm]
  psd a := by
    rw [crossMoment h]
    exact integral_nonneg fun ω => mul_self_nonneg _
  scale t := by rw [crossMoment h]; simpa [population,sq] using scale t
  orthogonal b t := by rw [crossMoment h]; exact orth b t

def empirical (X : ℕ → Ω → I → ℝ) (ω : Ω) (n : ℕ) : Gram I :=
  fun i j => (∑ k ∈ range n, X k ω i * X k ω j) / n

theorem sampleLimit {X : ℕ → Ω → I → ℝ}
    (h : ∀ i, MemLp (fun ω => X 0 ω i) 2 P)
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (empirical X ω) atTop (𝓝 (population P (X 0))) := by
  have one (i j : I) : ∀ᵐ ω ∂P, Tendsto (fun n => empirical X ω n i j)
      atTop (𝓝 (population P (X 0) i j)) := by
    have m : Measurable (fun z : I → ℝ => z i * z j) := by fun_prop
    exact strong_law_ae_real (fun k ω => X k ω i * X k ω j)
      ((h i).integrable_mul (h j)) (fun _ _ ne => (hi.indepFun ne).comp m m)
      (fun k => (hd k).comp m)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (one i)] with ω hω
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hω i)

end
end CausalEconometrics.EventQML
