import ProfileInference.EventWeights
import ProfileInference.EventHorizon

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

variable {I B : Type} [Fintype I] {fit : B → I → ℝ}
  {target : B → ℝ} {w y : I → ℝ} {b : B}

theorem projection (hw : Contrast fit target w) (hb : minimizes fit y b)
    (c : B) (u : I → ℝ) (hy : ∀ i, y i = fit c i + u i) :
    target b - target c = innerRow w u := by
  rw [hw.coefficient hb,← hw.extract c]
  simp only [innerRow,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [hy]; ring

/-- Each row has at most one event time. The omitted, untreated and pre-event
rows can be coded as none if their true and benchmark effects are zero. -/
def deviation (r : ℝ) (time : I → Option ℕ) (δ : I → ℕ → ℝ)
    (common : ℕ → ℝ) (i : I) : ℝ :=
  match time i with
  | none => 0
  | some k => response r (δ i) k - response r common k

theorem dynamicProjection (hw : Contrast fit target w) (hb : minimizes fit y b)
    (r : ℝ) (time : I → Option ℕ) (δ : I → ℕ → ℝ) (common : ℕ → ℝ)
    (c : B) (u : I → ℝ) (k : ℕ) (hc : target c = response r common k)
    (hy : ∀ i, y i = fit c i + (u i + deviation r time δ common i)) :
    target b - response r common k =
      innerRow w u + innerRow w (deviation r time δ common) := by
  rw [← hc,projection hw hb c _ hy]
  simp [innerRow,mul_add,sum_add_distrib]

/-- For exposed observations both outcomes follow Equation 14 with the same
pre-adoption state and inputs. The untreated regression disturbance includes
propagated shocks. It need not be the structural innovation. -/
structure Paths (r : ℝ) (time : I → Option ℕ) (δ : I → ℕ → ℝ)
    (base u y : I → ℝ) : Prop where
  untreated : ∀ i, time i = none → y i = base i + u i
  exposed : ∀ i k, time i = some k → ∃ pre f,
    base i + u i = outcome r pre f k ∧ y i = outcome r pre (f + δ i) k

def eventValue (r : ℝ) (δ : ℕ → ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => response r δ k

theorem pairedProjection (hw : Contrast fit target w) (hb : minimizes fit y b)
    (r : ℝ) (time : I → Option ℕ) (δ : I → ℕ → ℝ) (common : ℕ → ℝ)
    (c : B) (base u : I → ℝ) (k : ℕ) (hc : target c = response r common k)
    (model : ∀ i, fit c i = base i + eventValue r common (time i))
    (paths : Paths r time δ base u y) :
    target b - response r common k =
      innerRow w u + innerRow w (deviation r time δ common) := by
  apply dynamicProjection hw hb r time δ common c u k hc
  intro i
  rw [model]
  unfold deviation
  cases e : time i with
  | none => simp [eventValue,paths.untreated i e]
  | some j =>
    obtain ⟨pre,f,h₀,h₁⟩ := paths.exposed i j e
    have h := difference r pre (f + δ i) f j
    rw [← h₀,← h₁,add_sub_cancel_left] at h
    simp only [eventValue]
    linarith

theorem commonPath (hw : Contrast fit target w) (hb : minimizes fit y b)
    (r : ℝ) (time : I → Option ℕ) (δ : ℕ → ℝ)
    (c : B) (base u : I → ℝ) (k : ℕ) (hc : target c = response r δ k)
    (model : ∀ i, fit c i = base i + eventValue r δ (time i))
    (paths : Paths r time (fun _ => δ) base u y) :
    target b = response r δ k + innerRow w u := by
  have h := pairedProjection hw hb r time (fun _ => δ) δ c base u k hc model paths
  have hd : ∀ i, deviation r time (fun _ => δ) δ i = 0 := by
    intro i
    unfold deviation
    split <;> simp
  simp only [innerRow,hd,mul_zero,sum_const_zero,add_zero] at h
  unfold innerRow
  linarith

/-- Treatment selects baseline +1, the comparison group has baseline −1.
Untreated means at follow-up are a common drift plus r times baseline. -/
theorem selection (r drift δ : ℝ) :
    ((drift + r*1 + δ) - 1) - ((drift + r*(-1)) - (-1)) = δ + 2*(r-1) := by
  ring

theorem selectedParallel (r drift : ℝ) :
    (drift + r*1 - 1 = drift + r*(-1) - (-1)) ↔ r = 1 := by
  constructor <;> intro h <;> linarith

end
end CausalEconometrics.DynamicDID
