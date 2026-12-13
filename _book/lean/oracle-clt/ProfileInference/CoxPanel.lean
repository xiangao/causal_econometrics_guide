import ProfileInference.CoxCancel

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
open Timeline
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}
  {n i k : ℕ} {f : Past J → ℝ}

def panel (D : Design Z J) (z : ℕ → Z) (i : ℕ) : Row J := (D.x (z i),D.y (z i),D.event (z i))

def paid (D : Design Z J) (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) (i : ℕ)
    (z : ℕ → Z) := if D.event (z i) then payment n b d k f (D.panel z) (D.y (z i)) i else 0

def due (D : Design Z J) (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) (i : ℕ)
    (p : (ℕ → Z) × ℝ) :=
  Timeline.weight b (D.panel p.1) p.2 i * payment n b d k f (D.panel p.1) p.2 i

omit [MeasurableSpace Z] [MeasurableSpace Ω] in
theorem payRule (D : Design Z J) (U : ℕ → Ω → Z) (n : ℕ) (b d : J → ℝ)
    (k i : ℕ) (mf : Measurable f) (ω : Ω) :
    ∃ g : ℝ → (J → ℝ) → ℝ, Measurable (Function.uncurry g) ∧
      (∀ z, D.paid n b d k f i (refresh U i (ω,z)) = D.observed g z) ∧
      (∀ z t, D.due n b d k f i (refresh U i (ω,z),t) = D.active b t z * g t (D.x z)) := by
  let v (t : ℝ) (x : J → ℝ) := Function.update (D.panel (draw U ω)) i (x,t,false)
  have m : Measurable (Function.uncurry v) := by
    apply Measurable.of_eval
    intro j
    by_cases a : j = i
    · simp [Function.uncurry,v,a]
      fun_prop
    simp [Function.uncurry,v,a]
  let g (t : ℝ) (x : J → ℝ) := payment n b d k f (v t x) t i
  refine ⟨g,paymentMeas m measurable_fst n b d k i mf,?_⟩
  have l (z : Z) (t : ℝ) (a : t ≤ D.y z) :
      payment n b d k f (D.panel (refresh U i (ω,z))) t i = g t (D.x z) := by
    have e : cut (D.panel (refresh U i (ω,z))) t = cut (v t (D.x z)) t := by
      funext j
      by_cases u : j = i
      · simp [cut,panel,refresh,v,u,not_lt.mpr a]
      simp [cut,panel,refresh,v,u]
    unfold g
    rw [← visible, e, visible]
  constructor
  · intro z
    unfold paid observed
    rw [show refresh U i (ω,z) i = z by simp [refresh],l z _ le_rfl]
  intro z t
  unfold due
  have r : Timeline.weight b (D.panel (refresh U i (ω,z))) t i = D.active b t z := by
    simp [Timeline.weight,panel,active,mass,refresh]
  rw [r]
  by_cases a : t ≤ D.y z
  · rw [l z t a]
  simp [active,a]

namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data

omit data [IsProbabilityMeasure P] in
theorem panelMeas : Measurable D.panel :=
  Measurable.of_eval fun i => ((Measurable.of_eval h.mx).prodMk
    (h.my.prodMk h.me)).comp (measurable_pi_apply i)

omit data [IsProbabilityMeasure P] in
theorem paidMeas (n : ℕ) (b d : J → ℝ) (k i : ℕ) (mf : Measurable f) :
    Measurable (D.paid n b d k f i) :=
  Measurable.ite (statusMeas h.panelMeas i)
    (paymentMeas h.panelMeas (h.my.comp (measurable_pi_apply i)) n b d k i mf) measurable_const

omit data [IsProbabilityMeasure P] in
theorem dueMeas (n : ℕ) (b d : J → ℝ) (k i : ℕ) (mf : Measurable f) :
    Measurable (D.due n b d k f i) :=
  (weightMeas (h.panelMeas.comp measurable_fst) measurable_snd b i).mul
    (paymentMeas (h.panelMeas.comp measurable_fst) measurable_snd n b d k i mf)

end Regular
end Design

end
end CausalEconometrics.Cox
