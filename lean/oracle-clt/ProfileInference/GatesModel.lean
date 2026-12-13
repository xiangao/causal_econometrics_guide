import ProfileInference.GatesError

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

/-- One cumulative group, including a possible endpoint. S is the oracle
score, τ its conditional mean, c the effect at the boundary. -/
structure Tail (μ : Measure Z) (S τ : Z → ℝ) where
  p : ℝ
  c : ℝ
  mark : Z → ℝ
  ms : Measurable S
  mt : Measurable τ
  mm : Measurable mark
  lp : MemLp S 2 μ
  binary : ∀ z, mark z = 0 ∨ mark z = 1
  mass : ∫ z, mark z ∂μ = p
  unbiased : ∫ z, mark z * S z ∂μ = ∫ z, mark z * τ z ∂μ

variable {S τ : Z → ℝ}

namespace Tail
variable (A : Tail μ S τ)

def target := ∫ z, A.mark z * τ z ∂μ

def oracle (z : Z) := A.mark z*S z + A.c*(A.p-A.mark z)

def influence (z : Z) := A.oracle z - A.target

omit [IsProbabilityMeasure μ] in
theorem unit (z : Z) : |A.mark z| ≤ 1 := by rcases A.binary z with h|h <;> simp [h]

omit [IsProbabilityMeasure μ] in
theorem measurable : Measurable A.oracle :=
  (A.mm.mul A.ms).add (measurable_const.mul (measurable_const.sub A.mm))

theorem markLp : MemLp A.mark 2 μ :=
  MemLp.of_bound A.mm.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact A.unit z)

omit [IsProbabilityMeasure μ] in
theorem productLp : MemLp (fun z => A.mark z * S z) 2 μ :=
  BLP.OOB.weightedLp ⟨A.mark,A.mm,A.unit⟩ A.lp measurable_id

theorem moment : MemLp A.oracle 2 μ :=
  A.productLp.add (((memLp_const A.p).sub A.markLp).const_mul A.c)

theorem center : ∫ z, A.oracle z ∂μ = A.target := by
  have m := A.markLp.integrable (by norm_num)
  have i : Integrable (fun z => A.p-A.mark z) μ := (integrable_const _).sub m
  unfold oracle
  rw [integral_add (A.productLp.integrable (by norm_num)) (i.const_mul A.c),
    A.unbiased,integral_const_mul,integral_sub (integrable_const _) m,A.mass]
  simp [target]

end Tail

structure Selection (P : Measure Ω) {S τ : Z → ℝ} (A : Tail μ S τ) where
  flag : ℕ → ℕ → Ω → ℝ
  cut : ℕ → Ω → ℝ
  mf : ∀ n i, Measurable (flag n i)
  mc : ∀ n, Measurable (cut n)
  unit : ∀ n i t, flag n i t ∈ Set.Icc (0:ℝ) 1
  calibration : TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n*(avg flag n t-A.p)) atTop 0
  consistent : TendstoInMeasure P (fun n t => cut n t-A.c) atTop 0

variable {A : Tail μ S τ}

namespace Selection
variable (L : Selection P A)

def total (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => L.flag n i t * F n i t)

def row (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (t : Ω) :=
  L.flag n i t * F n i t + L.cut n t * (avg L.flag n t - L.flag n i t)

def fit (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (t : Ω) :=
  L.flag n i t * (F n i t - S (U i t))

def move (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) := L.flag n i t - A.mark (U i t)

def signal (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) := L.move U n i t * (τ (U i t)-A.c)

def noise (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) := L.move U n i t * (S (U i t)-τ (U i t))

def adjust (n i : ℕ) (t : Ω) :=
  (L.cut n t-A.c)*(avg L.flag n t-L.flag n i t) + A.c*(avg L.flag n t-A.p)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem split (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (t : Ω) :
    L.row F n i t - A.oracle (U i t) = L.fit U F n i t + L.signal U n i t +
      L.noise U n i t + L.adjust n i t := by
  unfold row Tail.oracle fit signal noise move adjust
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem samePoint (F : ℕ → ℕ → Ω → ℝ) : avg (L.row F) = L.total F := by
  funext n t
  by_cases hn : n = 0
  · simp [hn,avg,total,scoreMean]
  simp only [avg,total,row,scoreMean,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

end Selection

end
end CausalEconometrics.Gates
