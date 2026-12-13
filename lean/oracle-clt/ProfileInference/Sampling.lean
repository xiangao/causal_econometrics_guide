import ProfileInference.Arm

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace CausalEconometrics.ProfileInference

open Influence
noncomputable section

variable {Ω S I J L : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq I]

def mark (x : S → I) (u : I) (f : S → ℝ) (s : S) := if x s = u then f s else 0

/-- Finite-profile statement of correct specification. The two marked
expectations are zero in each profile, without conditioning on a random
sample cell count. Outcomes need only have finite second moment. -/
structure ArmLaw (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ)
    (p m : I → ℝ) : Prop where
  binary : ∀ t, a t = 0 ∨ a t = 1
  groups : ∀ u, MeasurableSet {t | x t = u}
  assign : Measurable a
  outcome : Measurable y
  moment : MemLp (fun ω => y (Z ω)) 2 P
  mass : ∀ u, 0 < ∫ ω, mark x u (fun _ => 1) (Z ω) ∂P
  count : ∀ u, 0 < ∫ ω, mark x u a (Z ω) ∂P
  balance : ∀ u, (∫ ω, mark x u (fun t => p (x t) - a t) (Z ω) ∂P) = 0
  resid : ∀ u, (∫ ω, mark x u (fun t => a t * (y t - m (x t))) (Z ω) ∂P) = 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → S} {x : S → I} {a y : S → ℝ}
    {p m : I → ℝ}

theorem markMeas (groups : ∀ u, MeasurableSet {t | x t = u}) (u : I)
    {f : S → ℝ} (hf : Measurable f) : Measurable (mark x u f) :=
  Measurable.ite (groups u) hf measurable_const

theorem ArmLaw.balanceMoment (law : ArmLaw P Z x a y p m) (mz : AEMeasurable Z P) (u : I) :
    let f := mark x u (fun t => p (x t) - a t)
    Measurable f ∧ MemLp (f ∘ Z) 2 P := by
  intro f
  have eq : f = mark x u (fun t => p u - a t) := by
    funext t
    by_cases h : x t = u <;> simp [f,mark,h]
  rw [eq]
  have meas : Measurable (mark x u (fun t => p u - a t)) :=
    markMeas law.groups u (measurable_const.sub law.assign)
  refine ⟨meas,MemLp.of_bound (meas.comp_aemeasurable mz).aestronglyMeasurable (|p u|+1) ?_⟩
  filter_upwards with ω
  simp only [Function.comp_apply,mark,Real.norm_eq_abs]
  split
  · exact (abs_sub _ _).trans (add_le_add le_rfl (by rcases law.binary (Z ω) with h|h <;> simp [h]))
  · simp; positivity

theorem ArmLaw.residualMoment (law : ArmLaw P Z x a y p m) (mz : AEMeasurable Z P) (u : I) :
    let f := mark x u (fun t => a t * (y t - m (x t)))
    Measurable f ∧ MemLp (f ∘ Z) 2 P := by
  intro f
  have eq : f = mark x u (fun t => a t * (y t - m u)) := by
    funext t
    by_cases h : x t = u <;> simp [f,mark,h]
  rw [eq]
  have meas : Measurable (mark x u (fun t => a t * (y t - m u))) :=
    markMeas law.groups u (law.assign.mul (law.outcome.sub measurable_const))
  refine ⟨meas, (law.moment.sub (memLp_const (m u))).mono
    (meas.comp_aemeasurable mz).aestronglyMeasurable ?_⟩
  filter_upwards with ω
  simp only [Function.comp_apply,mark,Pi.sub_apply]
  split
  · rcases law.binary (Z ω) with h|h <;> simp [h]
  · simp

variable {obs : ℕ → Ω → S}

omit [IsProbabilityMeasure P] in
private theorem profileSLLN (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (g : S → ℝ) (mg : Measurable g) (ig : Integrable (g ∘ obs 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => scoreMean n (fun i => g (obs i ω)))
      atTop (𝓝 (∫ ω, g (obs 0 ω) ∂P)) :=
  strong_law_ae_real (fun i => g ∘ obs i) ig
    (fun _ _ h => (indep.indepFun h).comp mg mg) (fun i => (ident i).comp mg)

private theorem profileRate (indep : iIndepFun obs P)
    (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (g : S → ℝ) (mg : Measurable g) (ig : MemLp (g ∘ obs 0) 2 P)
    (center : ∫ ω, g (obs 0 ω) ∂P = 0) :
    TendstoInMeasure P (fun n ω => scale n * scoreMean n (fun i => g (obs i ω))) atTop 0 :=
  centeredRate P (fun i => g ∘ obs i) ig
    (fun _ _ h => (indep.indepFun h).comp mg mg) (fun i => (ident i).comp mg) center

theorem ArmLaw.frequencies (law : ArmLaw P (obs 0) x a y p m)
    (indep : iIndepFun obs P) (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P) (u : I) :
    ∀ᵐ ω ∂P,
      (∃ v : ℝ, 0 < v ∧ Tendsto (fun n => cell n (fun i => x (obs i ω)) (fun _ => 1) u) atTop (𝓝 v)) ∧
      (∃ v : ℝ, 0 < v ∧ Tendsto (fun n => cell n (fun i => x (obs i ω)) (fun i => a (obs i ω)) u)
        atTop (𝓝 v)) ∧
      (∃ v : ℝ, Tendsto (fun n => cell n (fun i => x (obs i ω))
        (fun i => (a (obs i ω) * (y (obs i ω) - m (x (obs i ω))))^2) u) atTop (𝓝 v)) := by
  have mz := (ident 0).aemeasurable_fst
  have ma := markMeas law.groups u law.assign
  have mx : Measurable (mark x u (fun _ => 1)) := markMeas law.groups u measurable_const
  have freq := profileSLLN indep ident _ mx (Integrable.of_bound (mx.comp_aemeasurable mz).aestronglyMeasurable
    1 (Eventually.of_forall fun ω => by simp only [Function.comp_apply,mark]; split <;> simp))
  have count := profileSLLN indep ident _ ma (Integrable.of_bound (ma.comp_aemeasurable mz).aestronglyMeasurable
    1 (Eventually.of_forall fun ω => by
      simp only [Function.comp_apply,mark]
      split
      · rcases law.binary (obs 0 ω) with h|h <;> simp [h]
      · simp))
  let g := mark x u (fun t => a t * (y t - m (x t)))
  obtain ⟨mg,ig⟩ := law.residualMoment mz u
  have sq := profileSLLN indep ident (fun t => g t ^ 2) (mg.pow_const 2) ig.integrable_sq
  filter_upwards [freq,count,sq] with ω hf hc hv
  refine ⟨⟨_,law.mass u,hf⟩,⟨_,law.count u,hc⟩,⟨∫ ω, g (obs 0 ω)^2 ∂P,?_⟩⟩
  simpa only [g,mark,cell,ite_pow,zero_pow (by decide : 2 ≠ 0)] using hv

variable [Fintype I] [Fintype J] [Fintype L]

def armRows (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ) (p m : I → ℝ)
    (i : ℕ) (ω : Ω) := arm (a (obs i ω)) (y (obs i ω)) (p (x (obs i ω))) (m (x (obs i ω)))

def fittedRows (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (ε : ℝ)
    (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → L → ℝ) (n i : ℕ) (ω : Ω) :=
  armRows obs x a y (fittedProb ε z (β n ω)) (predictor w (γ n ω)) i ω

/-- The score equations are required only eventually, almost surely.
A failed early fit may use any finite fallback coefficients. -/
def Solves (P : Measure Ω) (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → L → ℝ) :=
  ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Fits (fun i => x (obs i ω)) (fun i => a (obs i ω))
    (fun i => y (obs i ω)) n z w (β n ω) (γ n ω)

def Errors (oracle : ℕ → Ω → ℝ) (fit : ℕ → ℕ → Ω → ℝ) (k : ℕ → ℕ) (ω : Ω) : Prop :=
  Tendsto (fun j => Real.sqrt (k j) *
    scoreMean (k j) (fun i => fit (k j) i ω - oracle i ω)) atTop (𝓝 0) ∧
  Tendsto (fun j => scoreMean (k j) (fun i => (fit (k j) i ω - oracle i ω)^2)) atTop (𝓝 0)

/-- The subsequence criterion for the scaled estimating equations. -/
def Approximates (P : Measure Ω) (obs : ℕ → Ω → S) (x : S → I) (a y : S → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → L → ℝ) :=
  ∀ ns : ℕ → ℕ, StrictMono ns → ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P,
    FitLimits (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
      (ns ∘ t) z w (fun j => β (ns (t j)) ω) (fun j => γ (ns (t j)) ω)

omit [MeasurableSpace S] [IsProbabilityMeasure P] in
theorem Solves.approximates {z : I → J → ℝ} {w : I → L → ℝ}
    {β : ℕ → Ω → J → ℝ} {γ : ℕ → Ω → L → ℝ} (fit : Solves P obs x a y z w β γ) :
    Approximates P obs x a y z w β γ := by
  intro ns inc
  refine ⟨id,strictMono_id,?_⟩
  filter_upwards [fit] with ω h
  apply Fits.limits
  exact inc.tendsto_atTop.eventually h

/-- Along any subsequence there is a further subsequence on which both
empirical errors vanish almost surely, with the mean scaled by sqrt(n). -/
theorem armSubsequenceApprox (indep : iIndepFun obs P) (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c : L → ℝ)
    (law : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (ε : ℝ) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → L → ℝ) (fits : Approximates P obs x a y z w β γ)
    (ns : ℕ → ℕ) (inc : StrictMono ns) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ᵐ ω ∂P, Errors
      (armRows obs x a y (prob z b) (predictor w c)) (fittedRows obs x a y z w ε β γ) (ns ∘ sub) ω := by
  let F := fun u => mark x u (fun t => prob z b (x t) - a t)
  let G := fun u => mark x u (fun t => a t * (y t - predictor w c (x t)))
  have mz := (ident 0).aemeasurable_fst
  have hF u := profileRate indep ident (F u) (law.balanceMoment mz u).1
    (law.balanceMoment mz u).2 (law.balance u)
  have hG u := profileRate indep ident (G u) (law.residualMoment mz u).1
    (law.residualMoment mz u).2 (law.resid u)
  obtain ⟨r,hr,bal⟩ := simultaneous P _ hF ns inc
  obtain ⟨s,hs,res⟩ := simultaneous P _ hG (ns ∘ r) (inc.comp hr)
  obtain ⟨t,ht,eq⟩ := fits (ns ∘ r ∘ s) (inc.comp (hr.comp hs))
  refine ⟨r ∘ s ∘ t,hr.comp (hs.comp ht),?_⟩
  have freq := ae_all_iff.mpr (law.frequencies indep ident)
  filter_upwards [freq,bal,res,eq] with ω h hb he hf
  let k := ns ∘ r ∘ s ∘ t
  have hk : StrictMono k := inc.comp (hr.comp (hs.comp ht))
  exact armLimitsApprox (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
    (fun i => law.binary (obs i ω)) z w b c (fun j => β (k j) ω) (fun j => γ (k j) ω)
    k hk ε overlap hf
    (fun u => by obtain ⟨v,hv,lim⟩ := (h u).1; exact ⟨v,hv,lim.comp hk.tendsto_atTop⟩)
    (fun u => by obtain ⟨v,hv,lim⟩ := (h u).2.1; exact ⟨v,hv,lim.comp hk.tendsto_atTop⟩)
    (fun u => by obtain ⟨v,lim⟩ := (h u).2.2; exact ⟨v,lim.comp hk.tendsto_atTop⟩)
    (fun u => (hb u).comp (hs.comp ht).tendsto_atTop) (fun u => (he u).comp ht.tendsto_atTop)

/-- Along any subsequence there is a further subsequence on which both
empirical errors vanish almost surely, with the mean scaled by sqrt(n). -/
theorem armSubsequence (indep : iIndepFun obs P) (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c : L → ℝ)
    (law : ArmLaw P (obs 0) x a y (prob z b) (predictor w c))
    (ε : ℝ) (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (β : ℕ → Ω → J → ℝ) (γ : ℕ → Ω → L → ℝ) (fits : Solves P obs x a y z w β γ)
    (ns : ℕ → ℕ) (inc : StrictMono ns) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ᵐ ω ∂P, Errors
      (armRows obs x a y (prob z b) (predictor w c)) (fittedRows obs x a y z w ε β γ) (ns ∘ sub) ω := by
  exact armSubsequenceApprox indep ident z w b c law ε overlap β γ fits.approximates ns inc

end
end CausalEconometrics.ProfileInference
