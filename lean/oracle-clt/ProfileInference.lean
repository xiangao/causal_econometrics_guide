import ProfileInference.BackdoorSolver
import ProfileInference.FrontDoorSupport
import ProfileInference.MediationDiagnostic
import ProfileInference.MediationConditions
import ProfileInference.CoxObserved
import ProfileInference.CoxHazard
import ProfileInference.CoxFailure
import ProfileInference.CoxInformation
import ProfileInference.KMUncapped
import ProfileInference.KMReverse
import ProfileInference.KMRectangles
import ProfileInference.KMEndpoint
import ProfileInference.KMTarget
import ProfileInference.KMGain
import ProfileInference.LTMLEFloor
import ProfileInference.LTMLEInterval
import ProfileInference.LTMLEInformation
import ProfileInference.IPTWDirection
import ProfileInference.IPTWVariance
import ProfileInference.IPTWMSM
import ProfileInference.IPTWLogit
import ProfileInference.GFormulaExchange
import ProfileInference.GFormulaKernel
import ProfileInference.GFormulaMoments
import ProfileInference.GFormulaRecursion
import ProfileInference.GFormulaSimulation
import ProfileInference.GFormulaSupport
import ProfileInference.CountIVJoint
import ProfileInference.CountIVExamples
import ProfileInference.CountIVLimit
import ProfileInference.CountIVQuadratic
import ProfileInference.PoissonCFDeviance
import ProfileInference.PoissonCFExclusion
import ProfileInference.PoissonCFNull
import ProfileInference.PoissonCFProfile
import ProfileInference.PoissonCFScale
import ProfileInference.PoissonCFSupport
import ProfileInference.PoissonCFSymmetry
import ProfileInference.RedrawZones
import ProfileInference.RedrawMoment
import ProfileInference.RedrawTrade
import ProfileInference.RedrawInvert
import ProfileInference.RedrawConditional
import ProfileInference.RedrawFocal
import ProfileInference.FormulaStage
import ProfileInference.FormulaLoss
import ProfileInference.FormulaConditional
import ProfileInference.FormulaOptimal
import ProfileInference.FormulaBinary
import ProfileInference.BartikRaw
import ProfileInference.BartikNormal
import ProfileInference.BartikSigns
import ProfileInference.BartikOLS
import ProfileInference.LotteryLaw
import ProfileInference.LotteryBalance
import ProfileInference.LotterySandwich
import ProfileInference.LotteryZero
import ProfileInference.CutoffSupport
import ProfileInference.CutoffInterval
import ProfileInference.CutoffQuarter
import ProfileInference.CutoffFuzzy
import ProfileInference.RichIVControls
import ProfileInference.RichIVConsistency
import ProfileInference.RichIVDrift
import ProfileInference.RichIVForest
import ProfileInference.RichIVTypes
import ProfileInference.ControlIVResidual
import ProfileInference.BinaryIVPairing
import ProfileInference.HonestPlugIn
import ProfileInference.HonestTruncation
import ProfileInference.HonestAggregation
import ProfileInference.StaggeredLeadMean
import ProfileInference.StaggeredLeadSelection
import ProfileInference.StaggeredPanel
import ProfileInference.StaggeredSaturated
import ProfileInference.StaggeredTrend
import ProfileInference.DoseEstimator
import ProfileInference.DoseLinear
import ProfileInference.DoseSelection
import ProfileInference.SynthScale
import ProfileInference.SynthDescent
import ProfileInference.SynthRank
import ProfileInference.ScorePanel
import ProfileInference.ScoreAdjustment
import ProfileInference.QMLShift
import ProfileInference.QMLPlugIn
import ProfileInference.QMLInnovation
import ProfileInference.QMLTrajectory
import ProfileInference.EventWindow
import ProfileInference.EventVariance
import ProfileInference.EventExample
import ProfileInference.EventFeedback
import ProfileInference.EventPosterior
import ProfileInference.SpatialGradient
import ProfileInference.CountEffect
import ProfileInference.DIDLinear
import ProfileInference.BCFCounter
import ProfileInference.BCFStationary
import ProfileInference.BARTSweep
import ProfileInference.LMTPFold
import ProfileInference.KernelBook
import ProfileInference.PanelBook
import ProfileInference.HoldoutCoverage
import ProfileInference.HoldoutRanking
import ProfileInference.GatesGap
import ProfileInference.GatesRank
import ProfileInference.OOBInterval
import ProfileInference.BLPExample
import ProfileInference.IRMInterval
import ProfileInference.IRMForest
import ProfileInference.LocalATE
import ProfileInference.LocalEfficiency
import ProfileInference.PathEfficiency
import ProfileInference.ForestSlope
import ProfileInference.PLRInterval
import ProfileInference.JointInterval
import ProfileInference.EntropySixVariance
import ProfileInference.EntropyGradient
import ProfileInference.Lalonde
import ProfileInference.StackedBirthweight
import ProfileInference.EndpointDerivative
import ProfileInference.RegressionCoverage
import ProfileInference.RegularCoverage
import ProfileInference.Uniform
import ProfileInference.BootstrapLaw
import ProfileInference.Coupling
import ProfileInference.QuantileGap
import ProfileInference.Existence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace CausalEconometrics.ProfileInference

open Influence
noncomputable section

variable {Ω S I J L : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

def oracleArm (x : S → I) (a y : S → ℝ) (p m : I → ℝ) (s : S) :=
  arm (a s) (y s) (p (x s)) (m (x s))

def standardized (P : Measure Ω) (Z : Ω → S) (x : S → I) (m : I → ℝ) :=
  ∑ u, m u * ∫ ω, mark x u (fun _ => 1) (Z ω) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → S} {x : S → I} {a y : S → ℝ}
    {p m : I → ℝ}

/-- Under the profile residual equations, the oracle augmented mean
has the standardized expectation and a finite second moment. -/
theorem ArmLaw.oracle (law : ArmLaw P Z x a y p m) (mz : AEMeasurable Z P) :
    Measurable (oracleArm x a y p m) ∧ MemLp (oracleArm x a y p m ∘ Z) 2 P ∧
    (∫ ω, oracleArm x a y p m (Z ω) ∂P) = standardized P Z x m := by
  let F := fun u => mark x u (fun _ => 1)
  let G := fun u => mark x u (fun s => a s * (y s - m (x s)))
  let H := fun u s => m u * F u s + (p u)⁻¹ * G u s
  have eq : oracleArm x a y p m = fun s => ∑ u, H u s := by
    funext s
    rw [Finset.sum_eq_single (x s)]
    · simp [H,F,G,mark,oracleArm,arm,div_eq_mul_inv,mul_comm]
    · intro u _ ne
      simp [H,F,G,mark,Ne.symm ne]
    · simp
  have fm (u) : Measurable (F u) := markMeas law.groups u measurable_const
  have gm (u) : Measurable (G u) := (law.residualMoment mz u).1
  have hm (u) : Measurable (H u) :=
    (measurable_const.mul (fm u)).add (measurable_const.mul (gm u))
  have f2 (u) : MemLp (F u ∘ Z) 2 P := by
    apply MemLp.of_bound ((fm u).comp_aemeasurable mz).aestronglyMeasurable 1
    filter_upwards with ω
    simp only [Function.comp_apply,F,mark]
    split <;> simp
  have g2 (u) : MemLp (G u ∘ Z) 2 P := (law.residualMoment mz u).2
  have h2 (u) : MemLp (H u ∘ Z) 2 P := ((f2 u).const_mul _).add ((g2 u).const_mul _)
  rw [eq]
  refine ⟨by fun_prop, memLp_finsetSum Finset.univ (f := fun u => H u ∘ Z) (fun u _ => h2 u),?_⟩
  rw [integral_finsetSum (f := fun u ω => H u (Z ω)) Finset.univ (fun u _ => (h2 u).integrable (by norm_num))]
  apply Finset.sum_congr rfl
  intro u _
  have zero : (∫ ω, G u (Z ω) ∂P) = 0 := law.resid u
  unfold H
  rw [integral_add (f := fun ω => m u * F u (Z ω)) (g := fun ω => (p u)⁻¹ * G u (Z ω)) (((f2 u).const_mul (m u)).integrable (by norm_num))
    (((g2 u).const_mul (p u)⁻¹).integrable (by norm_num)),
    integral_const_mul,integral_const_mul,zero,mul_zero,add_zero]

omit [MeasurableSpace Ω] in
/-- Combine errors evaluated on exactly the same subjects. -/
theorem Errors.sub {X Y : ℕ → Ω → ℝ} {F G : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ} {ω : Ω}
    (hf : Errors X F k ω) (hg : Errors Y G k ω) : Errors (X-Y) (F-G) k ω := by
  let f := fun j i => F (k j) i ω - X i ω
  let g := fun j i => G (k j) i ω - Y i ω
  have eq (j i) : (F-G) (k j) i ω - (X-Y) i ω = f j i - g j i := by
    simp only [Pi.sub_apply,f,g]; ring
  unfold Errors
  simp_rw [eq]
  constructor
  · have lim := hf.1.sub hg.1
    rw [sub_zero] at lim
    simpa only [scoreMean,Finset.sum_sub_distrib,sub_div,mul_sub,f,g] using lim
  · have upper := (hf.2.add hg.2).const_mul 2
    rw [add_zero,mul_zero] at upper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    · intro j
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    · intro j
      simp only [scoreMean,← add_div,← mul_div_assoc,← Finset.sum_add_distrib,Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      change (f j i - g j i)^2 ≤ 2 * (f j i ^ 2 + g j i ^ 2)
      nlinarith [sq_nonneg (f j i + g j i)]

omit [MeasurableSpace Ω] in
theorem Errors.comp {X : ℕ → Ω → ℝ} {F : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ} {ω : Ω}
    (h : Errors X F k ω) {s : ℕ → ℕ} (hs : StrictMono s) : Errors X F (k ∘ s) ω :=
  ⟨h.1.comp hs.tendsto_atTop,h.2.comp hs.tendsto_atTop⟩

omit [Fintype I] [DecidableEq I] in
theorem complementClip (z : I → J → ℝ) (b : J → ℝ) (u : I) (ε : ℝ) (le : ε ≤ 1-ε) :
    fittedProb ε z (-b) u = 1 - fittedProb ε z b u := by
  unfold fittedProb clip
  rw [complementProb]
  rcases le_total (prob z b u) ε with h|h
  · rw [max_eq_right h,min_eq_left le,min_eq_right (by grind)]
  · rw [max_eq_left h]
    rcases le_total (prob z b u) (1-ε) with t|t
    · rw [min_eq_left t,max_eq_left (by linarith),min_eq_left (by linarith)]
    · rw [min_eq_right t,max_eq_right (by linarith),min_eq_left le]
      ring

/-- There is only one logistic fit. The score equations for the
opposite arm follow by negating its coefficients. -/
theorem Fits.control {n : ℕ} {x : ℕ → I} {a y : ℕ → ℝ} {z : I → J → ℝ} {w : I → L → ℝ}
    {b : J → ℝ} {c : L → ℝ} (fit : Fits x a y n z w b c) (d : L → ℝ)
    (ols : ∀ j, ∑ u, w u j * (cell n x (fun i => 1-a i) u * predictor w d u -
      cell n x (fun i => (1-a i) * y i) u) = 0) :
    Fits x (fun i => 1-a i) y n z w (-b) d := by
  refine ⟨fun j => ?_,ols⟩
  have comp (u) : cell n x (fun i => 1-a i) u = cell n x (fun _ => 1) u - cell n x a u := by
    simpa using! cellBalance n x a (fun _ => 1) u
  convert congrArg Neg.neg (fit.logit j) using 1
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [comp,show Real.sigmoid (predictor z (-b) u) = 1 - Real.sigmoid (predictor z b u) from
      complementProb z b u]
    ring
  · simp

/-- The two fitted-score requirements follow jointly by applying the
subsequence criterion to the common sample. -/
theorem empiricalErrors (X : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ)
    (mx : ∀ i, AEMeasurable (X i) P) (mf : ∀ n i, AEMeasurable (F n i) P)
    (sub : ∀ ns : ℕ → ℕ, StrictMono ns →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P, Errors X F (ns ∘ r) ω) :
    TendstoInMeasure P (fun n ω => scoreMean n (fun i => (F n i ω - X i ω)^2)) atTop 0 ∧
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      scoreMean n (fun i => F n i ω - X i ω)) atTop 0 := by
  constructor
  · apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by dsimp [scoreMean]; fun_prop)).2
    intro ns h
    obtain ⟨r,hr,ae⟩ := sub ns h
    exact ⟨r,hr,ae.mono fun _ e => e.2⟩
  · apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by dsimp [scoreMean]; fun_prop)).2
    intro ns h
    obtain ⟨r,hr,ae⟩ := sub ns h
    exact ⟨r,hr,ae.mono fun _ e => e.1⟩

def oracleContrast (x : S → I) (a y : S → ℝ) (z : I → J → ℝ) (w : I → L → ℝ)
    (b : J → ℝ) (c d : L → ℝ) :=
  oracleArm x a y (prob z b) (predictor w c) -
  oracleArm x (fun s => 1-a s) y (prob z (-b)) (predictor w d)

def fittedContrast (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (ε : ℝ)
    (β : ℕ → Ω → J → ℝ) (γ η : ℕ → Ω → L → ℝ) :=
  fittedRows obs x a y z w ε β γ -
  fittedRows obs x (fun s => 1-a s) y z w ε (fun n ω => -β n ω) η

/-- Coverage when the mean equations of each arm are small in probability. -/
theorem approximateProfileCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (ε : ℝ) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (β : ℕ → Ω → J → ℝ) (γ η : ℕ → Ω → L → ℝ)
    (fits : Approximates P obs x a y z w β γ)
    (ctrl : Approximates P obs x (fun s => 1-a s) y z w (fun n ω => -β n ω) η)
    (meas : ∀ n i, AEMeasurable (fittedContrast obs x a y z w ε β γ η n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := fittedContrast obs x a y z w ε β γ η
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  intro ψ F estimate se
  let g := oracleContrast x a y z w b c d
  let X := fun i => g ∘ obs i
  have mz := (ident 0).aemeasurable_fst
  obtain ⟨m1,h1,e1⟩ := treated.oracle mz
  obtain ⟨m0,h0,e0⟩ := control.oracle mz
  have mg : Measurable g := m1.sub m0
  have moment : MemLp (X 0) 2 P := h1.sub h0
  have center : (∫ ω, X 0 ω ∂P) = ψ := by
    refine (integral_sub (h1.integrable (by norm_num)) (h0.integrable (by norm_num))).trans ?_
    simp only [Function.comp_apply,e1,e0,ψ,standardized,sub_mul,Finset.sum_sub_distrib]
  have over (u) : prob z (-b) u ∈ Set.Icc ε (1-ε) := by
    rw [complementProb]
    obtain ⟨lo,hi⟩ := overlap u
    constructor <;> linarith
  have mx (i) : AEMeasurable (X i) P := mg.comp_aemeasurable (ident i).aemeasurable_fst
  obtain ⟨mse,avg⟩ := empiricalErrors X F mx meas (by
    intro ns inc
    obtain ⟨r,hr,ae1⟩ := armSubsequenceApprox indep ident z w b c treated ε overlap β γ fits ns inc
    obtain ⟨s,hs,ae0⟩ := armSubsequenceApprox indep ident z w (-b) d control ε over
      (fun n ω => -β n ω) η ctrl (ns ∘ r) (inc.comp hr)
    refine ⟨r ∘ s,hr.comp hs,?_⟩
    filter_upwards [ae1,ae0] with ω t u
    exact (t.comp hs).sub u)
  exact fittedRowInference P X moment (indep.comp (fun _ => g) (fun _ => mg))
    (fun i => (ident i).comp mg) ψ crit nonneg center σ positive variance F meas mse avg


/-- Chapter 4, Estimation with AIPW. The empirical score errors, the
variance limit and the Gaussian limit are all derived. The fitted logistic
score and both arm normal equations need only hold eventually a.s. -/
theorem profileWaldCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (ε : ℝ) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (β : ℕ → Ω → J → ℝ) (γ η : ℕ → Ω → L → ℝ)
    (fits : Solves P obs x a y z w β γ)
    (ols : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ j,
      let group := fun i => x (obs i ω)
      let ctrl := fun i => 1-a (obs i ω)
      ∑ u, w u j * (cell n group ctrl u * predictor w (η n ω) u -
        cell n group (fun i => ctrl i * y (obs i ω)) u) = 0)
    (meas : ∀ n i, AEMeasurable (fittedContrast obs x a y z w ε β γ η n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := fittedContrast obs x a y z w ε β γ η
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  have ctrl : Solves P obs x (fun s => 1-a s) y z w (fun n ω => -β n ω) η := by
    filter_upwards [fits,ols] with ω ht hc
    filter_upwards [ht,hc] with n hn he
    exact hn.control (η n ω) he
  exact approximateProfileCoverage obs indep ident z w b c d treated control ε overlap β γ η
    fits.approximates ctrl.approximates meas σ positive variance crit nonneg

/-- Row score as written in the smoking-cessation example. The outcome
regression uses a baseline coefficient and a treatment interaction. -/
def chapterScore (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (ε : ℝ) (β : ℕ → Ω → J → ℝ)
    (base shift : ℕ → Ω → L → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  let t := obs i ω
  let q := fittedProb ε z (β n ω) (x t)
  let f₀ := predictor w (base n ω) (x t)
  let f₁ := f₀ + predictor w (shift n ω) (x t)
  (a t * (y t-f₁) / q + f₁) - ((1-a t) * (y t-f₀) / (1-q) + f₀)

omit [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I] [DecidableEq I] in
theorem chapterScoreEq (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (ε : ℝ) (le : ε ≤ 1-ε)
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ) :
    chapterScore obs x a y z w ε β base shift =
      fittedContrast obs x a y z w ε β (base+shift) base := by
  funext n i ω
  simp only [chapterScore,fittedContrast,Pi.sub_apply,fittedRows,armRows,arm,complementClip _ _ _ _ le,
    Pi.add_apply,predictor,add_mul,Finset.sum_add_distrib]
  ring

private theorem rowApproxCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (ε : ℝ) (le : ε ≤ 1-ε) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (fit : RowAccuracy P obs x a y z w β base shift)
    (meas : ∀ n i, AEMeasurable (chapterScore obs x a y z w ε β base shift n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := chapterScore obs x a y z w ε β base shift
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  rw [chapterScoreEq _ _ _ _ _ _ _ le] at meas ⊢
  obtain ⟨h₁,h₀⟩ := fit.arms treated.binary
  exact approximateProfileCoverage obs indep ident z w b c d treated control ε overlap
    β (base+shift) base h₁ h₀ meas σ positive variance crit nonneg

private theorem rowWaldCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (ε : ℝ) (le : ε ≤ 1-ε) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (fit : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      RowEquations (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
        n z w (β n ω) (base n ω) (shift n ω))
    (meas : ∀ n i, AEMeasurable (chapterScore obs x a y z w ε β base shift n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := chapterScore obs x a y z w ε β base shift
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  rw [chapterScoreEq _ _ _ _ _ _ _ le] at meas ⊢
  refine profileWaldCoverage obs indep ident z w b c d treated control ε
    overlap β (base+shift) base ?_ ?_ meas σ positive variance crit nonneg
  · filter_upwards [fit] with ω h
    filter_upwards [h] with n hn
    exact (hn.toProfiles (fun i => treated.binary (obs i ω))).1
  · filter_upwards [fit] with ω h
    filter_upwards [h] with n hn
    exact (hn.toProfiles (fun i => treated.binary (obs i ω))).2

/-- Coverage of the Chapter 4 interval with the actual clipping thresholds
and row equations, targeting the population standardized contrast. -/
theorem smokingIntervalCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (overlap : ∀ u, prob z b u ∈ Set.Icc (1/100) (99/100))
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (fit : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      RowEquations (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
        n z w (β n ω) (base n ω) (shift n ω))
    (meas : ∀ n i, AEMeasurable (chapterScore obs x a y z w (1/100) β base shift n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := chapterScore obs x a y z w (1/100) β base shift
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  exact rowWaldCoverage obs indep ident z w b c d treated control (1/100) (by norm_num)
    (by norm_num; exact overlap) β base shift fit meas σ positive variance crit nonneg

def unclippedScore (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (β : ℕ → Ω → J → ℝ)
    (base shift : ℕ → Ω → L → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  let t := obs i ω
  let q := prob z (β n ω) (x t)
  let f₀ := predictor w (base n ω) (x t)
  let f₁ := f₀ + predictor w (shift n ω) (x t)
  (a t * (y t-f₁) / q + f₁) - ((1-a t) * (y t-f₀) / (1-q) + f₀)

omit [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I] [DecidableEq I] in
theorem unclippedScoreEq (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (β : ℕ → Ω → J → ℝ)
    (base shift : ℕ → Ω → L → ℝ) :
    unclippedScore obs x a y z w β base shift = chapterScore obs x a y z w 0 β base shift := by
  have raw (coef : J → ℝ) (u) : fittedProb 0 z coef u = prob z coef u := by
    unfold fittedProb clip prob
    rw [sub_zero,max_eq_left (Real.sigmoid_nonneg _),min_eq_left (Real.sigmoid_le_one _)]
  funext n i ω
  simp only [chapterScore,unclippedScore,raw]

/-- Chapter 6 uses the raw probabilities and the critical value 1.96.
The two feature maps may depend on different parts of the common profile. -/
theorem birthweightIntervalCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (fit : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      RowEquations (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
        n z w (β n ω) (base n ω) (shift n ω))
    (meas : ∀ n i, AEMeasurable (unclippedScore obs x a y z w β base shift n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := unclippedScore obs x a y z w β base shift
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ 1.96 := by
  rw [unclippedScoreEq] at meas ⊢
  exact rowWaldCoverage obs indep ident z w b c d treated control 0 (by norm_num)
    (fun u => ⟨Real.sigmoid_nonneg _,by rw [sub_zero]; exact Real.sigmoid_le_one _⟩)
    β base shift fit meas σ positive variance 1.96 (by norm_num)

/-- Chapter 4 with numerical regression scores and clipping at 0.01 and 0.99. -/
theorem smokingApproxCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (overlap : ∀ u, prob z b u ∈ Set.Icc (1/100) (99/100))
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (fit : RowAccuracy P obs x a y z w β base shift)
    (meas : ∀ n i, AEMeasurable (chapterScore obs x a y z w (1/100) β base shift n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := chapterScore obs x a y z w (1/100) β base shift
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  exact rowApproxCoverage obs indep ident z w b c d treated control (1/100) (by norm_num)
    (by norm_num; exact overlap) β base shift fit meas σ positive variance crit nonneg

/-- Chapter 6 with numerical regression scores and raw probabilities. -/
theorem birthweightApproxCoverage (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (fit : RowAccuracy P obs x a y z w β base shift)
    (meas : ∀ n i, AEMeasurable (unclippedScore obs x a y z w β base shift n i) P)
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let F := unclippedScore obs x a y z w β base shift
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ 1.96 := by
  rw [unclippedScoreEq] at meas ⊢
  exact rowApproxCoverage obs indep ident z w b c d treated control 0 (by norm_num)
    (fun u => ⟨Real.sigmoid_nonneg _,by rw [sub_zero]; exact Real.sigmoid_le_one _⟩)
    β base shift fit meas σ positive variance 1.96 (by norm_num)

omit [IsProbabilityMeasure P] in
/-- Measurability of the score follows from observable data and
measurable coefficient vectors, including at clipping boundaries. -/
theorem chapterScoreMeas (obs : ℕ → Ω → S) (mz : ∀ i, AEMeasurable (obs i) P)
    (groups : ∀ u, MeasurableSet {r | x r = u}) (ma : Measurable a) (my : Measurable y)
    (z : I → J → ℝ) (w : I → L → ℝ) (ε : ℝ)
    (β : ℕ → Ω → J → ℝ) (base shift : ℕ → Ω → L → ℝ)
    (mb : ∀ n, AEMeasurable (β n) P) (mc : ∀ n, AEMeasurable (base n) P)
    (md : ∀ n, AEMeasurable (shift n) P) (n i : ℕ) :
    AEMeasurable (chapterScore obs x a y z w ε β base shift n i) P := by
  have zf j : AEMeasurable (fun ω => z (x (obs i ω)) j) P :=
    (featureMeasurable groups (fun u => z u j)).comp_aemeasurable (mz i)
  have wf j : AEMeasurable (fun ω => w (x (obs i ω)) j) P :=
    (featureMeasurable groups (fun u => w u j)).comp_aemeasurable (mz i)
  have ms : Measurable Real.sigmoid := (continuous_iff_continuousAt.mpr
    fun t => (Real.hasDerivAt_sigmoid t).continuousAt).measurable
  have mq : AEMeasurable (fun ω => fittedProb ε z (β n ω) (x (obs i ω))) P := by
    have mp : AEMeasurable (fun ω => predictor z (β n ω) (x (obs i ω))) P :=
      Finset.aemeasurable_fun_sum _ fun j _ => ((mb n).eval j).mul (zf j)
    exact ((ms.comp_aemeasurable mp).max aemeasurable_const).min aemeasurable_const
  have m₀ : AEMeasurable (fun ω => predictor w (base n ω) (x (obs i ω))) P :=
    Finset.aemeasurable_fun_sum _ fun j _ => ((mc n).eval j).mul (wf j)
  have m₁ : AEMeasurable (fun ω => predictor w (shift n ω) (x (obs i ω))) P :=
    Finset.aemeasurable_fun_sum _ fun j _ => ((md n).eval j).mul (wf j)
  have tr := ma.comp_aemeasurable (mz i)
  have out := my.comp_aemeasurable (mz i)
  have one : AEMeasurable (fun _ : Ω => (1 : ℝ)) P := aemeasurable_const
  have treated := m₀.add m₁
  exact (((tr.mul (out.sub treated)).div mq).add treated).sub
    ((((one.sub tr).mul (out.sub m₀)).div (one.sub mq)).add m₀)

variable {z : I → J → ℝ} {w : I → L → ℝ}

/-- Coverage for every measurable fitting rule using the first n
observations and passing the root tolerance check. -/
theorem CheckedRule.coverage (fit : CheckedRule x a y z w)
    (obs : ℕ → Ω → S) (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (b : J → ℝ) (c d : L → ℝ)
    (treated : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (control : ArmLaw P (obs 0) x (fun s => 1-a s) y (prob z (-b)) (predictor w d))
    (ε : ℝ) (le : ε ≤ 1-ε) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (σ : NNReal) (positive : 0 < σ)
    (variance : Var[oracleContrast x a y z w b c d ∘ obs 0; P] = (σ : ℝ)^2)
    (crit : ℝ) (nonneg : 0 ≤ crit) :
    let ψ := standardized P (obs 0) x (fun u => predictor w c u - predictor w d u)
    let data := fun ω i => obs i ω
    let F := chapterScore obs x a y z w ε (fun n => fit.β n ∘ data)
      (fun n => fit.base n ∘ data) (fun n => fit.shift n ∘ data)
    let estimate := fun n ω => scoreMean n (fun i => F n i ω)
    let se := fun n ω => scoreSE n (fun i => F n i ω)
    WaldLimits P estimate se ψ σ crit := by
  let data := fun ω i => obs i ω
  have mz i := (ident i).aemeasurable_fst
  have m : AEMeasurable data P := AEMeasurable.of_eval mz
  refine rowApproxCoverage obs indep ident z w b c d treated control ε le overlap
    (fun n => fit.β n ∘ data) (fun n => fit.base n ∘ data) (fun n => fit.shift n ∘ data)
    ?_ ?_ σ positive variance crit nonneg
  · apply RowAccuracy.ofTolerance _ rootTolerance
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    symm
    apply nonpos_iff_eq_zero.mp
    rw [← measure_empty (μ := P)]
    apply measure_mono
    exact fun ω h => h (fit.check n hn (data ω))
  · exact chapterScoreMeas obs mz treated.groups treated.assign treated.outcome z w ε _ _ _
      (fun n => (fit.measurable n).1.comp_aemeasurable m)
      (fun n => (fit.measurable n).2.1.comp_aemeasurable m)
      (fun n => (fit.measurable n).2.2.comp_aemeasurable m)

end
end CausalEconometrics.ProfileInference
