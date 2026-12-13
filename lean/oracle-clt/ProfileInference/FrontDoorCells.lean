import ProfileInference.RowPercentile

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

/-- The last index selects the cell mass or its outcome total. -/
abbrev Cell := Bool × Bool × Bool
abbrev Table := Cell → ℝ
abbrev Record := Bool × Bool × ℝ

def features (x : Record) (i : Cell) :=
  if x.1 = i.1 ∧ x.2.1 = i.2.1 then (if i.2.2 then x.2.2 else 1) else 0

theorem featuresMeas : Measurable features := by
  apply Measurable.of_eval
  rintro ⟨a,m,b⟩
  have mset : MeasurableSet {x : Record | x.1 = a ∧ x.2.1 = m} :=
    ((measurableSet_singleton a).preimage measurable_fst).inter
      ((measurableSet_singleton m).preimage measurable_snd.fst)
  cases b <;> simp [features] <;> exact Measurable.ite mset (by fun_prop) measurable_const

def mass (q : Table) (a : Bool) := q (a,false,false) + q (a,true,false)

def uptake (q : Table) (a : Bool) := q (a,true,false) / mass q a

def outcome (q : Table) (a m : Bool) := q (a,m,true) / q (a,m,false)

def gap (q : Table) (a : Bool) := outcome q a true - outcome q a false

def estimate (q : Table) :=
  (uptake q true - uptake q false) *
    ((1 - mass q true) * gap q false + mass q true * gap q true)

def Support (q : Table) := ∀ a m, 0 < q (a,m,false)

theorem estimateMeas : Measurable estimate := by
  unfold estimate gap outcome uptake mass
  fun_prop

theorem smooth {q : Table} (h : Support q) : ContDiffAt ℝ 1 estimate q := by
  have up (a) : ContDiffAt ℝ 1 (fun z => uptake z a) q :=
    ContDiffAt.fun_div (by fun_prop) (by unfold mass; fun_prop)
      (add_pos (h a false) (h a true)).ne'
  have g (a) : ContDiffAt ℝ 1 (fun z => gap z a) q := by
    have y (m) : ContDiffAt ℝ 1 (fun z => outcome z a m) q :=
      ContDiffAt.fun_div (by fun_prop) (by fun_prop) (h a m).ne'
    exact (y true).sub (y false)
  have wt : ContDiffAt ℝ 1 (fun z => mass z true) q := by unfold mass; fun_prop
  exact ((up true).sub (up false)).mul
    (((contDiffAt_const.sub wt).mul (g false)).add (wt.mul (g true)))

theorem identified {q : Table} {τ : ℝ} (h : ∀ a, gap q a = τ) :
    estimate q = τ * (uptake q true - uptake q false) := by
  rw [estimate,h,h]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Record} {R : ℕ → ℕ → Ω → ℕ}

theorem featureStudy (h : Seeds P U)
    (mom : MemLp (fun w => (U 0 w).2.2) 3 P) : Study P U features := by
  refine ⟨h,featuresMeas,memLp_pi_iff.mpr ?_⟩
  rintro ⟨a,m,b⟩
  let s := {w | (U 0 w).1 = a ∧ (U 0 w).2.1 = m}
  have ms : MeasurableSet s := ((measurableSet_singleton a).preimage (h.meas 0).fst).inter
    ((measurableSet_singleton m).preimage (h.meas 0).snd.fst)
  have eq : (fun w => features (U 0 w) (a,m,b)) =
      s.indicator (fun w => if b then (U 0 w).2.2 else (1:ℝ)) := by
    funext w
    simp [features,Set.indicator,s]
  rw [eq]
  apply MemLp.indicator ms.nullMeasurableSet
  cases b
  · exact memLp_const (1:ℝ)
  · exact mom

def variance (P : Measure Ω) (U : ℕ → Ω → Record) :=
  spread P U features (fderiv ℝ estimate (target P U features))

/-- The treatment and mediator are binary. No discretization of Y. -/
theorem frontDoor500 (h : Seeds P U) (r : Indices P R)
    (mom : MemLp (fun w => (U 0 w).2.2) 3 P)
    (pos : Support (target P U features)) (nondeg : variance P U ≠ 0)
    {τ : ℝ} (shift : ∀ a, gap (target P U features) a = τ) :
    Intervals500 (repeated P 500)
      (τ * (uptake (target P U features) true - uptake (target P U features) false))
      (refits 500 R U features estimate) (gaussianReal 0 (variance P U)) := by
  rw [← identified shift]
  have sm := smooth pos
  exact (featureStudy h mom).percentiles r estimateMeas
    (sm.hasStrictFDerivAt (sm.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero) nondeg

end
end CausalEconometrics.FrontDoor
