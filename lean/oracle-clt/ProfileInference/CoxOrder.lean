import ProfileInference.CoxInference

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J]
  {D : Design Z J} {U : ℕ → Ω → Z}
  {b : J → ℝ} {r : ℕ → Ω → ℕ → ℝ}

def entry (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ) (b d : J → ℝ)
    (n : ℕ) (ω : Ω) (i : ℕ) := D.slope (fun j => U j ω) (r n ω) n i b d

def scoreAt (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ) (b : J → ℝ)
    (n : ℕ) (ω : Ω) := D.scores (fun j => U j ω) (r n ω) n b

def direction (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ) (b d : J → ℝ)
    (n : ℕ) (ω : Ω) := lin (normalized (D.scoreAt U r b) n ω) d

theorem project (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ)
    (b d : J → ℝ) (n : ℕ) (ω : Ω) :
    D.direction U r b d n ω = Real.sqrt n * scoreMean n (D.entry U r b d n ω) := by
  change _ = _ * D.gradient (fun i => U i ω) (r n ω) n b d
  rw [components]
  simp only [direction,normalized,scoreAt,lin,mul_sum,mul_assoc]

def second (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ) (b d : J → ℝ)
    (n : ℕ) (ω : Ω) := scoreMean n (fun i => (D.entry U r b d n ω i)^2)

structure Order (n : ℕ) where
  index : ℕ ≃ ℕ
  keep : ∀ i, i < n ↔ index i < n

def increment (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ) (b d : J → ℝ)
    (n : ℕ) (πn : Ω → Order n) (i : ℕ) (ω : Ω) :=
  D.entry U r b d n ω ((πn ω).index i) / Real.sqrt n

theorem rearrange (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ)
    (b d : J → ℝ) (n : ℕ) (πn : Ω → Order n) (ω : Ω) :
    (∑ i ∈ range n, D.increment U r b d n πn i ω) = D.direction U r b d n ω ∧
    Sequential.energy (fun i => D.increment U r b d n πn i ω) n = D.second U r b d n ω := by
  let o := πn ω
  have e (f : ℕ → ℝ) : ∑ i ∈ range n, f ((πn ω).index i) = ∑ i ∈ range n, f i :=
    sum_bijective _ o.index.bijective (fun i => by simpa only [mem_range] using o.keep i)
      (fun _ _ => rfl)
  rw [project]
  constructor
  · simp only [increment,← sum_div,e (D.entry U r b d n ω),scoreMean]
    by_cases hn : n = 0
    · simp [hn]
    have p : 0 < (n:ℝ) := by positivity
    field_simp
    rw [Real.sq_sqrt p.le,mul_comm]
  simp only [Sequential.energy,increment,second,scoreMean,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    ← sum_div]
  exact congrArg (· / (n:ℝ)) (e (fun i => (D.entry U r b d n ω i)^2))

end Design

end
end CausalEconometrics.Cox
