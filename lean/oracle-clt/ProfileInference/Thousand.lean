import ProfileInference.Percentile
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

/-- R's type 7 rule on B+1 draws. Positions in Lean start at zero.
The cap on each index only matters outside the probability range. -/
def type7 {B : ℕ} (p : ℝ) (x : Fin (B+1) → ℝ) :=
  let h := (B:ℝ)*p
  let i := ⌊h⌋₊
  blend ⟨min i B,by omega⟩ ⟨min (i+1) B,by omega⟩ (h-i) x

theorem chapterLower (x : Fin 1000 → ℝ) :
    type7 (1/40) x = blend 24 25 (39/40) x := by
  have h : ⌊((999:ℕ):ℝ) * (1/40)⌋₊ = 24 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold type7
  dsimp only
  simp only [h]
  norm_num

theorem chapterUpper (x : Fin 1000 → ℝ) :
    type7 (39/40) x = blend (25:Fin 1000).rev (24:Fin 1000).rev (1-39/40) x := by
  have h : ⌊((999:ℕ):ℝ) * (39/40)⌋₊ = 974 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold type7
  dsimp only
  simp only [h]
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {s t : ℕ → ℝ} {L U : ℝ}
    {lo hi : ℕ → Ω → ℝ} {A C : ℕ → Ω → Fin 1000 → ℝ}

theorem chapterTail (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    miss μ (24:Fin 1000) 25 (39/40) ∈ Set.Icc (25/1001) (26/1001) := by
  have h := missBounds μ (i := (24:Fin 1000)) (j := 25) (r := 39/40)
    (by decide) (by constructor <;> norm_num)
  norm_num at h ⊢
  exact h

/-- The distribution-free rank guarantee for Chapter 5, conditional
on the two joint bootstrap limits at one fixed sensitivity level. -/
theorem chapterCoverage (left : BootstrapLaw P μ s L lo A)
    (right : BootstrapLaw P ν t (-U) (-hi) (-C))
    (hs : ∀ᶠ n in atTop, 0 < s n) (ht : ∀ᶠ n in atTop, 0 < t n) :
    AtLeast (949/1001) (fun n => coverage P L U (fun ω => type7 (1/40) (A n ω))
      (fun ω => type7 (39/40) (C n ω))) := by
  simp_rw [chapterLower,chapterUpper]
  intro c hc
  exact intervalLimit left right hs ht _ _ _ c (by
    linarith [(chapterTail μ).2,(chapterTail ν).2])

/-- Replacing interpolation by order statistics 25 and 976 gives a
lower limit of 951/1001 without assuming independent endpoints. -/
theorem outwardCoverage (left : BootstrapLaw P μ s L lo A)
    (right : BootstrapLaw P ν t (-U) (-hi) (-C))
    (hs : ∀ᶠ n in atTop, 0 < s n) (ht : ∀ᶠ n in atTop, 0 < t n) :
    AtLeast (951/1001) (fun n => coverage P L U (fun ω => order 24 (A n ω))
      (fun ω => order 975 (C n ω))) := by
  have h := rankCoverage left right hs ht (i := 24) (j := 24) (r := 0) le_rfl
    ⟨le_rfl,zero_le_one⟩
  norm_num [blend] at h
  exact h

/-- At a point, e.g. the grid value Λ=1, the limiting coverage
uses both tails exactly. -/
theorem chapterPoint (left : BootstrapLaw P μ s L lo A)
    (right : BootstrapLaw P ν t (-L) (-lo) (-A))
    (hs : ∀ᶠ n in atTop, 0 < s n) (ht : ∀ᶠ n in atTop, 0 < t n)
    (meas : ∀ n, Measurable (A n)) :
    Tendsto (fun n => coverage P L L (fun ω => type7 (1/40) (A n ω))
      (fun ω => type7 (39/40) (A n ω))) atTop
      (𝓝 (1 - (miss μ (24:Fin 1000) 25 (39/40) + miss ν (24:Fin 1000) 25 (39/40)))) := by
  simp_rw [chapterLower,chapterUpper]
  exact pointLimit left right hs ht meas (by decide) (by constructor <;> norm_num) (by decide)

end
end CausalEconometrics.Bootstrap
