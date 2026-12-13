import ProfileInference.IRMLearner

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IRM
open ATT Influence CrossFit
noncomputable section
variable {X Z Ω K : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {δ : ℝ} {H : Population X μ δ} {J : Treated H} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}

def augmented (a y q f g : ℝ) := g-f + a*(y-g)/q - (1-a)*(y-f)/(1-q)

def rows (J : Treated H) (Q F G : ∀ k, Rule X Z split k) (U : ℕ → Ω → Z) :=
  armDifference J (fun k => learner H J.overlap (Q k) (F k))
    (fun k => learner J.reverse H.overlap (Q k).rev (G k)) U

omit [MeasurableSpace Ω] in
theorem rowFormula (J : Treated H) (Q F G : ∀ k, Rule X Z split k)
    (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) (hi : i < n) :
    let k := split n i
    let tr := block U (training k split n) t
    let z := U i t
    let x := H.x z
    rows J Q F G U n i t = augmented (H.a z) (H.y z)
      (truncate δ ((Q k).pred n tr x)) ((F k).pred n tr x) ((G k).pred n tr x) := by
  intro k tr z x
  have h : δ ≤ 1-δ := by linarith [J.overlap x,H.overlap x]
  rw [rows,armFormula J _ _ U n i t hi]
  simp only [learner,Rule.rev,clipComplement _ h,sub_sub_cancel,augmented]
  dsimp [k,tr,z,x]
  ring

variable (B : ℕ → ℕ → Ω → ℝ)

omit [MeasurableSpace Ω] in
theorem pooled {n : ℕ} (hn : 0 < n) (t : Ω) (θ : ℝ) :
    scoreMean n (fun i => B n i t - θ) = avg B n t - θ := by
  unfold avg scoreMean
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

omit [MeasurableSpace Ω] in
theorem uniqueRoot {n : ℕ} (hn : 0 < n) (t : Ω) (θ : ℝ) :
    scoreMean n (fun i => (-1)*θ + B n i t) = 0 ↔ θ = avg B n t := by
  simp only [neg_one_mul,neg_add_eq_sub,pooled B hn,sub_eq_zero]
  exact eq_comm

omit [MeasurableSpace Ω] in
theorem centered (n : ℕ) (t : Ω) : scoreMean n (fun i => demean B n i t) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · simp [scoreMean]
  rw [show (fun i => demean B n i t) = (fun i => B n i t - avg B n t) from rfl,
    pooled B p,sub_self]

def meat (n : ℕ) (t : Ω) := scoreMean n (fun i => (demean B n i t)^2)

def se (n : ℕ) (t : Ω) := Real.sqrt (meat B n t / n)

omit [MeasurableSpace Ω] in
theorem meatEq (n : ℕ) (t : Ω) :
    meat B n t = scoreSpread n (fun i => demean B n i t) := by
  simp [scoreSpread,centered,meat]

end
end CausalEconometrics.IRM
