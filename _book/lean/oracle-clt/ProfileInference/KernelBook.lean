import ProfileInference.KernelInterval
import ProfileInference.KernelDesign

open MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

def design (D X₁ X₂ : Vec ι) : Fin 7 → Vec ι :=
  ![WithLp.toLp 2 (fun _ => 1),D,WithLp.toLp 2 (fun i => D i ^ 2),X₁,X₂,
    WithLp.toLp 2 (fun i => D i * X₁ i),WithLp.toLp 2 (fun i => D i * X₂ i)]

def response (d : ℝ) := 1 + 2*d - 0.15*d^2

def signal (D X₁ X₂ : Vec ι) : Vec ι :=
  WithLp.toLp 2 (fun i => response (D i) + 0.3*(X₁ i - X₂ i))

def coefficients : Fin 7 → ℝ := ![1,2,-0.15,0.3,-0.3,0,0]

def average (x : Vec ι) := (∑ i, x i) / (Fintype.card ι : ℝ)

def target (X₁ X₂ : Vec ι) (d : ℝ) : Fin 7 → ℝ :=
  ![1,d,d^2,average X₁,average X₂,d*average X₁,d*average X₂]

variable (D X₁ X₂ : Vec ι)

theorem correctModel :
    signal D X₁ X₂ = fitted (design D X₁ X₂) coefficients := by
  ext i
  simp [signal,response,fitted,design,coefficients,Fin.sum_univ_succ]
  ring

theorem targetFeatures [Nonempty ι] (d : ℝ) (j : Fin 7) :
    target X₁ X₂ d j = average (design (WithLp.toLp 2 (fun _ => d)) X₁ X₂ j) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  fin_cases j <;> simp [target,average,design,← Finset.mul_sum,hn,mul_div_assoc]

theorem sampleTarget (hg : IsUnit (gram (design D X₁ X₂)).det) (d : ℝ) :
    ⟪prediction (design D X₁ X₂) (target X₁ X₂ d),signal D X₁ X₂⟫ =
      response d + 0.3*(average X₁-average X₂) := by
  rw [correctModel,standardized _ hg]
  simp [target,response,coefficients,Fin.sum_univ_succ]
  ring

def pairedSE {X : Fin 7 → Vec ι} (t₁ t₀ : Fin 7 → ℝ) (w₁ w₀ : ι → ℝ) (y : Vec ι) :=
  se (columns X) (prediction X t₁ - prediction X t₀) (normalized w₁-normalized w₀) y

/-- Fixed design. Each raw weight vector may depend on all doses and
covariates but is held fixed as we draw the Gaussian errors. -/
theorem dosePairCoverage [Nonempty ι] (hg : IsUnit (gram (design D X₁ X₂)).det)
    (n : 8 < Fintype.card ι) (d₁ d₀ : ℝ) (w₁ w₀ : ι → ℝ)
    (hk : normalized w₁ - normalized w₀ ∉ columns (design D X₁ X₂))
    {σ : ℝ} (hs : 0 < σ) (q : ℝ) :
    let X := design D X₁ X₂
    let t₁ := target X₁ X₂ d₁
    let t₀ := target X₁ X₂ d₀
    stdGaussian (Vec ι) {z |
      let y := signal D X₁ X₂ + σ • z
      |dr X t₁ w₁ y - dr X t₀ w₀ y - (response d₁ - response d₀)| ≤
        q * pairedSE (X := X) t₁ t₀ w₁ w₀ y} =
      student (Fintype.card ι - 8) (central q) := by
  intro X t₁ t₀
  let W := columns X
  let k := normalized w₁ - normalized w₀
  let a := prediction X t₁ - prediction X t₀
  have ha : a ∈ W := W.sub_mem (fittedMem X _) (fittedMem X _)
  have hm : signal D X₁ X₂ ∈ W := by rw [correctModel]; exact fittedMem _ _
  have hdf : df (augment W k) = Fintype.card ι - 8 := by
    rw [kernelDF W k hk,show finrank ℝ W = 7 from fullRank X hg]
    omega
  have h := kernelCoverage W a k _ σ ha hm (nonzeroWeight W a k hk ha) hs
    (by rw [hdf]; omega) q
  have center : ⟪a,signal D X₁ X₂⟫ = response d₁-response d₀ := by
    unfold a X t₁ t₀
    rw [inner_sub_left,sampleTarget _ _ _ hg,sampleTarget _ _ _ hg]
    ring
  rw [hdf,center] at h
  simp_rw [drEstimate X hg,kernelPair]
  exact h

theorem contrast62 : response 6 - response 2 = 3.2 := by norm_num [response]

end
end CausalEconometrics.Dose
