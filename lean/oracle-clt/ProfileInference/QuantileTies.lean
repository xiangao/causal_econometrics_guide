import ProfileInference.QuantileSampling
import ProfileInference.Existence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ProfileInference.Quantile
open Influence
noncomputable section

variable {Ω S I K : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq I]

def below (y q : ℝ) : ℝ := if y < q then 1 else 0
def through (y q : ℝ) : ℝ := if y ≤ q then 1 else 0

/-- The conditional CDF immediately before q is at most τ, and the
CDF at q is at least τ. Multiply through by the arm's profile mass. -/
def Conditional (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ)
    (τ : ℝ) (q : I → ℝ) :=
  ∀ u, pop P Z x (fun r => a r * below (y r) (q u)) u ≤ τ * pop P Z x a u ∧
    τ * pop P Z x a u ≤ pop P Z x (fun r => a r * through (y r) (q u)) u

theorem interpolate {l t h : ℝ} (lo : l ≤ t) (hi : t ≤ h) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, (1-r)*l + r*h = t := by
  rcases (lo.trans hi).eq_or_lt with eq|lt
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  · have hd := sub_pos.mpr lt
    refine ⟨(t-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr lo) hd.le,
      (div_le_one hd).mpr (by linarith)⟩,?_⟩
    field_simp
    ring

def mixed (τ r y q : ℝ) := (1-r)*below y q + r*through y q - τ

theorem mixedSlope (τ r y q : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Slope τ y q (mixed τ r y q) := by
  rcases lt_trichotomy y q with lt|eq|gt
  · simp [Slope,mixed,below,through,lt,lt.le,lt.not_gt]
  · subst y
    simp [Slope,mixed,below,through]
    constructor <;> linarith [hr.1,hr.2]
  · simp [Slope,mixed,below,through,gt,gt.not_gt,gt.not_ge]

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → S}
    {x : S → I} {a y : S → ℝ} {p q : I → ℝ} {τ : ℝ}

omit [IsProbabilityMeasure P] in
theorem markedMoment (mz : AEMeasurable Z P) (groups : ∀ u, MeasurableSet {r | x r = u})
    (u : I) {v : S → ℝ} (mv : Measurable v) (iv : Integrable (v ∘ Z) P) :
    Integrable (fun ω => mark x u v (Z ω)) P := by
  refine iv.mono ((markMeas groups u mv).comp_aemeasurable mz).aestronglyMeasurable ?_
  filter_upwards with ω
  simp only [Function.comp_apply,mark]
  split <;> simp

theorem mixedPop (law : Design P Z x a y p) (mz : AEMeasurable Z P)
    (u : I) (r : I → ℝ) (q : I → ℝ) (τ : ℝ) :
    pop P Z x (fun s => a s * mixed τ (r (x s)) (y s) (q (x s))) u =
      (1-r u)*pop P Z x (fun s => a s * below (y s) (q u)) u +
        r u*pop P Z x (fun s => a s * through (y s) (q u)) u - τ*pop P Z x a u := by
  let f := fun s => a s * below (y s) (q u)
  let h := fun s => a s * through (y s) (q u)
  have aux (v : S → ℝ) (mv : Measurable v) (bound : ∀ s, ‖v s‖ ≤ 1) :
      Integrable (fun ω => mark x u v (Z ω)) P :=
    markedMoment mz law.groups u mv (Integrable.of_bound (mv.comp_aemeasurable mz).aestronglyMeasurable
      1 (Eventually.of_forall fun ω => bound (Z ω)))
  have ia := aux a law.assign (fun s => by rcases law.binary s with ha|ha <;> simp [ha])
  have il := aux f (law.assign.mul (Measurable.ite
    (measurableSet_lt law.outcome measurable_const) measurable_const measurable_const))
    (fun s => by rcases law.binary s with ha|ha <;> simp [f,below,ha] ; split <;> simp)
  have ih := aux h (law.assign.mul (Measurable.ite
    (measurableSet_le law.outcome measurable_const) measurable_const measurable_const))
    (fun s => by rcases law.binary s with ha|ha <;> simp [h,through,ha] ; split <;> simp)
  have eq (s) : mark x u (fun s => a s * mixed τ (r (x s)) (y s) (q (x s))) s =
      ((1-r u)*mark x u f s + r u*mark x u h s) - τ*mark x u a s := by
    by_cases he : x s = u <;> simp [mark,he,f,h,mixed] ; ring
  unfold pop
  simp_rw [eq]
  rw [integral_sub (f := fun ω => (1-r u)*mark x u f (Z ω) + r u*mark x u h (Z ω))
    ((il.const_mul _).add (ih.const_mul _)) (ia.const_mul τ),
    integral_add (il.const_mul _) (ih.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul]

variable [Fintype I] [Fintype K]

theorem Conditional.centered (h : Conditional P Z x a y τ q) (law : Design P Z x a y p)
    (mz : AEMeasurable Z P) :
    ∃ g : S → ℝ, Measurable g ∧ (∀ s, Slope τ (y s) (q (x s)) (g s)) ∧
      ∀ u, pop P Z x (fun s => a s * g s) u = 0 := by
  choose r hr center using fun u => interpolate (h u).1 (h u).2
  refine ⟨fun s => mixed τ (r (x s)) (y s) (q (x s)),?_,
    fun s => mixedSlope _ _ _ _ (hr _),fun u => ?_⟩
  · have mr := featureMeasurable law.groups r
    have mq := featureMeasurable law.groups q
    have my := law.outcome
    unfold mixed below through
    exact (((measurable_const.sub mr).mul (Measurable.ite (measurableSet_lt my mq)
      measurable_const measurable_const)).add (mr.mul (Measurable.ite (measurableSet_le my mq)
      measurable_const measurable_const))).sub measurable_const
  · rw [mixedPop law mz,center u,sub_self]

theorem Conditional.certificate {w : I → K → ℝ} {c : K → ℝ}
    (h : Conditional P Z x a y τ (predictor w c)) (law : Design P Z x a y p)
    (mz : AEMeasurable Z P) : ∃ g, Certificate P Z x a y p τ w c g := by
  obtain ⟨g,mg,hs,hg⟩ := h.centered law mz
  exact ⟨g,mg,hs,fun j => by simp [popGrad,hg]⟩

end
end CausalEconometrics.ProfileInference.Quantile
