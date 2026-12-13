import ProfileInference.ScoreGradient
import ProfileInference.ScoreInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

open EventQML
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Vec I} {D : Design (Vec J) I T}
variable [DecidableEq J] {θ : Vec J} {c : Vec J → ℝ}

def restrict (D : Design (Vec J) I T) (K : Set (Vec J)) : Design K I T :=
  ⟨D.flag,fun x => D.row x.val,fun x => D.variance x.val,fun x => D.pos x.val⟩

/-- The population argument is on an open parameterization. The compact set
only restricts the search. Score accuracy is a separate numerical requirement. -/
theorem Panel.fit (s : Panel P U) (h : Smooth D)
    (v : D.Valid (population P (U 0)) θ) {K : Set (Vec J)} (hk : IsCompact K) (ht : θ ∈ K)
    (hid : ∀ b ∈ K, (∀ t, D.variance θ t = D.variance b t ∧
      D.excess (population P (U 0)) θ b t = 0) → b = θ)
    (b : ℕ → Ω → K) (mb : ∀ n, Measurable (fun ω => (b n ω).val))
    (err : ℕ → Ω → ℝ) (he : ∀ᵐ ω ∂P, Tendsto (fun n => err n ω) atTop (𝓝 0))
    (hf : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      D.average U ω n (b n ω).val ≤ D.average U ω n θ + err n ω)
    (acc : TendstoInMeasure P (fun (n : ℕ) ω =>
      Real.sqrt n * ‖gradient D (b n ω).val (avg (products U) n ω)‖) atTop 0) :
    Fit P (products U) (gradient D) θ (fun n ω => (b n ω).val) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have vk : (restrict D K).Valid (population P (U 0)) ⟨θ,ht⟩ :=
    ⟨v.mass,v.symm,v.psd,v.scale,fun x => v.orthogonal x.val⟩
  have lim := EventQML.consistent (restrict D K) ⟨θ,ht⟩
    (fun t i => (h.row t i).continuous.comp continuous_subtype_val)
    (fun t => (h.scale t).continuous.comp continuous_subtype_val)
    U (fun i => (s.fourth i).mono_exponent (by norm_num)) s.ind s.law vk
    (fun x hx => Subtype.ext (hid x.val x.property hx)) b err he hf
  refine ⟨mb,?_,acc⟩
  filter_upwards [lim] with ω hω
  exact continuous_subtype_val.continuousAt.tendsto.comp hω

theorem Panel.coverage (s : Panel P U) (h : Smooth D)
    (v : D.Valid (population P (U 0)) θ) (hc : ContDiff ℝ 1 c)
    (rank : (bread (gradient D) θ (Function.uncurry (population P (U 0)))).IsInvertible)
    {b : ℕ → Ω → Vec J} (f : Fit P (products U) (gradient D) θ b)
    (pos : 0 < variance P (products U) (gradient D) c θ (Function.uncurry (population P (U 0))))
    (z : ℝ) (hz : 0 ≤ z) :
    Influence.WaldLimits P (fun n ω => c (b n ω)) (se (products U) (gradient D) c b)
      (c θ) (Real.sqrt (variance P (products U) (gradient D) c θ
        (Function.uncurry (population P (U 0))))) z :=
  (h.regular v hc rank).interval s.sample f pos z hz

end
end CausalEconometrics.QMLInference
