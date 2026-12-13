import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

def arm (P : Measure Ω) (Z : Ω → Bool) (z : Bool) (V : Ω → ℝ) :=
  (∫ ω in {w | Z w = z}, V ω ∂P) / P.real {w | Z w = z}

def contrast (P : Measure Ω) (Z : Ω → Bool) (V : Ω → ℝ) :=
  arm P Z true V - arm P Z false V

def bit (z : Bool) : ℝ := if z then 1 else 0

theorem onArm {Z : Ω → Bool} (mz : Measurable Z) (z : Bool) :
    MeasurableSet {ω | Z ω = z} := mz (measurableSet_singleton z)

theorem randomized {S : Type} [MeasurableSpace S] {Z : Ω → Bool} {U : Ω → S}
    (hz : Measurable Z) (hu : Measurable U) (e : IndepFun Z U P)
    (z : Bool) (pos : 0 < P.real {ω | Z ω = z}) (f : S → ℝ) (hf : Measurable f)
    (v : Ω → ℝ) (hv : ∀ ω, Z ω = z → v ω = f (U ω)) :
    arm P Z z v = ∫ ω, f (U ω) ∂P := by
  let a := fun t : Bool => if t = z then (1:ℝ) else 0
  have ma : Measurable a := measurable_of_finite _
  have k := (e.comp ma hf).integral_mul_eq_mul_integral
    (ma.comp hz).aestronglyMeasurable (hf.comp hu).aestronglyMeasurable
  have eq : a ∘ Z = {ω | Z ω = z}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp [Set.indicator,a]
  have prod : (a ∘ Z) * (f ∘ U) = {ω | Z ω = z}.indicator v := by
    funext ω
    by_cases h : Z ω = z
    · simp [a,h,hv ω h]
    simp [a,h]
  rw [prod, integral_indicator (onArm hz z), eq, integral_indicator_const _ (onArm hz z),
    smul_eq_mul, mul_one] at k
  rw [arm,k,mul_div_cancel_left₀ _ pos.ne']
  rfl

/-- Exclusion is built into Y. The instrument changes the selected
treatment coordinate, with no separate instrument argument in Y. -/
structure Trial (Ω : Type) where
  Z : Ω → Bool
  W : Bool → Ω → Bool
  Y : Bool → Ω → ℝ

abbrev State := (Bool → Bool) × (Bool → ℝ)

namespace Trial
variable (D : Trial Ω)
def latent (ω : Ω) : State := (fun z => D.W z ω, fun d => D.Y d ω)
def uptake (ω : Ω) := D.W (D.Z ω) ω
def outcome (ω : Ω) := D.Y (D.uptake ω) ω
def obs (ω : Ω) := (D.Z ω,D.uptake ω,D.outcome ω)
def received := bit ∘ D.uptake
def C := {ω | D.W false ω = false ∧ D.W true ω = true}
def F := {ω | D.W false ω = true ∧ D.W true ω = false}
def gain (ω : Ω) := D.Y true ω - D.Y false ω
def value (f : Bool → ℝ → ℝ) (ω : Ω) := f (D.uptake ω) (D.outcome ω)
def response (f : Bool → ℝ → ℝ) (z : Bool) (ω : Ω) :=
  f (D.W z ω) (D.Y (D.W z ω) ω)
def diff (f : Bool → ℝ → ℝ) (ω : Ω) :=
  f true (D.Y true ω) - f false (D.Y false ω)

structure Randomized (P : Measure Ω) : Prop where
  mz : Measurable D.Z
  mw : ∀ z, Measurable (D.W z)
  my : ∀ d, Measurable (D.Y d)
  indep : IndepFun D.Z D.latent P
  overlap : ∀ z, 0 < P.real {ω | D.Z ω = z}

def MonotoneUptake (P : Measure Ω) := ∀ᵐ ω ∂P, D.W false ω = true → D.W true ω = true

theorem mlatent (h : D.Randomized P) : Measurable D.latent :=
  (Measurable.of_eval h.mw).prodMk (Measurable.of_eval h.my)

theorem mC (h : D.Randomized P) : MeasurableSet D.C :=
  (onArm (h.mw false) false).inter (onArm (h.mw true) true)

theorem mF (h : D.Randomized P) : MeasurableSet D.F :=
  (onArm (h.mw false) true).inter (onArm (h.mw true) false)

theorem measurableSelect {X : Type} [MeasurableSpace X] {V : X → Bool}
    {U : Bool → X → ℝ} (hv : Measurable V) (hu : ∀ d, Measurable (U d)) :
    Measurable fun x => U (V x) x := by
  have e : (fun x => U (V x) x) =
      fun x => if V x = true then U true x else U false x := by
    funext x
    cases V x <;> simp
  rw [e]
  exact Measurable.ite (onArm hv true) (hu true) (hu false)

theorem muptake (h : D.Randomized P) : Measurable D.uptake := by
  have e : D.uptake = fun ω => if D.Z ω = true then D.W true ω else D.W false ω := by
    funext ω
    cases hz : D.Z ω <;> simp [uptake,hz]
  rw [e]
  exact Measurable.ite (onArm h.mz true) (h.mw true) (h.mw false)

theorem observedArm (h : D.Randomized P) (z : Bool) (f : Bool → ℝ → ℝ)
    (hf : ∀ d, Measurable (f d)) :
    arm P D.Z z (D.value f) = ∫ ω, D.response f z ω ∂P := by
  let g : State → ℝ := fun s => f (s.1 z) (s.2 (s.1 z))
  have mg : Measurable g := measurableSelect (U := fun d (s : State) => f d (s.2 d))
    (V := fun s => s.1 z) measurable_fst.eval (fun d => (hf d).comp measurable_snd.eval)
  exact randomized h.mz (D.mlatent h) h.indep z (h.overlap z) g mg _
    (fun ω e => by simp [value,outcome,uptake,e,g,latent])

end Trial

end
end CausalEconometrics.BinaryIV
