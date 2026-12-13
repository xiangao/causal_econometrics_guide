import ProfileInference.BARTProduct

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

namespace Block
variable {I S J : Type} [Fintype I] [Fintype J] (B : Block I S)

abbrev Joint (J : Type) := (J → B.State) × ℝ

/-- B.data.r contains the centered outcomes. The weight vector in the
template is replaced by the current common precision. -/
def rss (x : J → B.State) :=
  ∑ i, (B.data.r i - ∑ j, B.predict i (x j))^2

theorem rssNonneg (x : J → B.State) : 0 ≤ B.rss x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop]
theorem measurable_rss : Measurable (B.rss (J := J)) := by unfold rss; fun_prop

def density (p : B.Joint J) := Noise.kernel (B.rss p.1) p.2

theorem validDensity : Valid (B.density (J := J)) :=
  ⟨by unfold density Noise.kernel; fun_prop,fun p => Noise.kernelBound (B.rssNonneg p.1) p.2⟩

variable [DecidableEq J] (k : J)

def partialY (x : J → B.State) (i : I) :=
  B.data.r i - ∑ j ∈ Finset.univ.erase k, B.predict i (x j)

@[fun_prop]
theorem measurable_partialY (i : I) : Measurable (fun x => B.partialY k x i) := by
  unfold partialY
  fun_prop

def block (p : B.Joint J) : Block I S :=
  { B with data := ⟨B.partialY k p.1,fun _ => Noise.prec p.2,B.data.v,B.data.priorPos,
      fun _ => Noise.precPos _⟩ }

def put (p : B.Joint J) (u : B.State) : B.Joint J := (Function.update p.1 k u,p.2)

omit [Fintype J] in
theorem measurable_put (p : B.Joint J) : Measurable (B.put k p) :=
  (measurable_update p.1).prodMk measurable_const

theorem blockPut (p : B.Joint J) (u : B.State) :
    B.block k (B.put k p u) = B.block k p := by
  have h : B.partialY k (Function.update p.1 k u) = B.partialY k p.1 := by
    funext i
    unfold partialY
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold block put
  dsimp only
  rw [h]

theorem densityPut (p : B.Joint J) (s : S) (x : B.labels s → ℝ) :
    B.density (B.put k p (B.tree s x)) = (B.block k p).data.kernel (x ∘ B.route s) := by
  have e (i : I) : (∑ j, B.predict i ((B.put k p (B.tree s x)).1 j)) =
      (∑ j ∈ Finset.univ.erase k, B.predict i (p.1 j)) + x (B.route s i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp only [put,Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold density Noise.kernel rss Data.kernel
  simp_rw [e,← sub_sub,Finset.mul_sum,Finset.sum_div,Real.exp_sum]
  rfl

variable [Fintype S]
def testAt (p : B.Joint J) (f : B.Joint J → ℝ) : (B.block k p).Test :=
  fun s x => f (B.put k p (B.tree s x))

theorem slotFormula (p : B.Joint J) {f : B.Joint J → ℝ} (h : Valid f) :
    (∫ u, B.density (B.put k p u) * f (B.put k p u) ∂B.treePrior) =
      ∑ s, (B.block k p).joint s (B.testAt k p f) := by
  rw [B.mixture ((B.validDensity.mul h).comp (B.measurable_put k p))]
  simp only [B.densityPut]
  rfl

end Block

end
end CausalEconometrics.BART
