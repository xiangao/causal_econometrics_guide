import ProfileInference.IPTWLimit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

/-- Cells in order 00, 10, 01, 11. This is the solution for the
sum of slopes in the main library's additiveMSMContrast. -/
def additive (w m : Fin 4 → ℝ) :=
  m 3 - m 0 + (m 3 - m 1 - m 2 + m 0) * (1/w 0 - 1/w 3) /
    (1/w 0 + 1/w 1 + 1/w 2 + 1/w 3)

theorem msmLimit {w m : Fin 4 → ℝ} (pos : ∀ i, 0 < w i)
    {W M : ℕ → Fin 4 → ℝ}
    (mass : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i)))
    (mean : ∀ i, Tendsto (fun n => M n i) atTop (𝓝 (m i))) :
    Tendsto (fun n => additive (W n) (M n)) atTop (𝓝 (additive w m)) := by
  have inv (i) : Tendsto (fun n => 1/W n i) atTop (𝓝 (1/w i)) :=
    tendsto_const_nhds.div (mass i) (pos i).ne'
  have den := (((inv 0).add (inv 1)).add (inv 2)).add (inv 3)
  have h : 0 < 1/w 0 + 1/w 1 + 1/w 2 + 1/w 3 := by
    have := pos 0
    have := pos 1
    have := pos 2
    have := pos 3
    positivity
  have cross := (((mean 3).sub (mean 1)).sub (mean 2)).add (mean 0)
  exact ((mean 3).sub (mean 0)).add
    ((cross.mul ((inv 0).sub (inv 3))).div den h.ne')

theorem estimated {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {q : ℝ}
    (cap : Tendsto u atTop (𝓝 q)) {z i : Fin 4 → ℕ → ℝ}
    {w b : Fin 4 → ℝ} (pos : ∀ j, 0 < w j)
    (num : ∀ j, Moments (z j) x y q (b j)) (den : ∀ j, Moments (i j) x y q (w j)) :
    let W := fun n j => weighted n (i j) (y n) (u n)
    let M := fun n j => weighted n (z j) (y n) (u n) / W n j
    Tendsto (fun n => additive (W n) (M n)) atTop (𝓝 (additive w (fun j => b j / w j))) := by
  intro W M
  exact msmLimit (W := W) (M := M) pos (fun j => fitted cap (den j))
    (fun j => cellLimit cap (num j) (den j) (pos j))

end
end CausalEconometrics.IPTW
