import ProfileInference.SpatialStable

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

namespace Cell
variable {I Z K : Type} [Fintype I] [Fintype Z] [DecidableEq Z]
    [Fintype K] [DecidableEq K] {D : Cell I} {p : I → ℝ} {z : I → Z}
    {U : Potential I} {later : I → K} {F : Z → Fit}

def plug (D : Cell I) (p : I → ℝ) (z : I → Z) (F : Z → Fit) (r : Z → ℝ) :=
  avg (p * retained z r) (D.score z F)

variable {freq : ℕ → I → ℝ} {fits : ℕ → Z → Fit}

theorem plugLimit (h : D.Identified p z U later)
    (law : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (p i)))
    (conv : ∀ k, Fit.Converges (fun n => fits n k) (F k))
    {r : Z → ℝ} {keep : ℕ → Z → ℝ} (stable : ∀ᶠ n in atTop, keep n = r)
    (v : ∀ k, r k ≠ 0 → (F k).Valid)
    (ok : ∀ k, r k ≠ 0 → D.Correct (part p z k) (F k))
    (mass : total (risk p z * r) ≠ 0) :
    Tendsto (fun n => D.plug (freq n) z (fits n) (keep n)) atTop
      (𝓝 (avg (risk p z * r) (D.effects p z U))) := by
  rw [← restrictedDR h r v ok]
  have den : Tendsto (fun n => total (freq n * retained z r)) atTop
      (𝓝 (total (p * retained z r))) :=
    tendsto_finsetSum _ (fun i _ => (law i).mul tendsto_const_nhds)
  have num : Tendsto (fun n => moment (freq n * retained z r) (D.score z (fits n))) atTop
      (𝓝 (moment (p * retained z r) (D.score z F))) := by
    unfold moment
    apply tendsto_finsetSum
    intro i _
    by_cases e : r (z i) = 0
    · simp [retained,e]
    exact ((law i).mul tendsto_const_nhds).mul
      (signalLimit D i (conv (z i)) (v _ e))
  rw [← stratifyMass] at mass
  apply (num.div den mass).congr'
  filter_upwards [stable] with n eq
  rw [eq]
  rfl

theorem consistent (h : D.Identified p z U later)
    (law : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (p i)))
    (conv : ∀ k, Fit.Converges (fun n => fits n k) (F k))
    (v : ∀ k, (F k).Valid) (ok : ∀ k, D.Correct (part p z k) (F k))
    (mass : total p ≠ 0) :
    Tendsto (fun n => avg (freq n) (D.score z (fits n))) atTop
      (𝓝 (D.target p z U)) := by
  have e := plugLimit h law conv (r := 1) (keep := fun _ => 1)
    (Eventually.of_forall fun _ => rfl) (fun k _ => v k) (fun k _ => ok k)
    (by rw [mul_one,riskTotal]; exact mass)
  have one : retained z 1 = 1 := rfl
  simpa only [plug,one,mul_one,target] using e

theorem trimmedLimit (h : D.Identified p z U later)
    (law : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (p i)))
    (conv : ∀ k, Fit.Converges (fun n => fits n k) (F k))
    {ε : ℝ} (he : 0 ≤ ε) (s : ∀ k, (F k).Away ε)
    (ok : ∀ k, (F k).keep ε → D.Correct (part p z k) (F k))
    (mass : total (risk p z * fun k => (F k).retain ε) ≠ 0) :
    Tendsto (fun n => D.plug (freq n) z (fits n) (fun k => (fits n k).retain ε))
      atTop (𝓝 (avg (risk p z * fun k => (F k).retain ε) (D.effects p z U))) := by
  classical
  have e (k : Z) (a : (F k).retain ε ≠ 0) : (F k).keep ε := by
    by_contra ne
    simp [Fit.retain,ne] at a
  apply plugLimit h law conv _ (fun k a w =>
    (sq_nonneg ε).trans_lt (trimFloor he (e k a) w)) (fun k a => ok k (e k a)) mass
  filter_upwards [eventually_all.mpr (fun k => (conv k).selection (s k))] with n hn
  exact funext hn

end Cell

end
end CausalEconometrics.Spatial
