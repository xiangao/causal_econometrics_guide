import ProfileInference.DoseLaw

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

def pos := Ioi (0:ℝ)

theorem posMeas : MeasurableSet pos := measurableSet_Ioi

def treated (μ : Measure ℝ) (f : ℝ → ℝ) := (∫ g in pos, f g ∂μ) / μ.real pos

structure Design (μ : Measure ℝ) : Prop where
  nonneg : ∀ᵐ g ∂μ, 0 ≤ g
  atom : μ {0} ≠ 0
  active : μ pos ≠ 0

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}

theorem realPos {s : Set ℝ} (hs : μ s ≠ 0) : 0 < μ.real s :=
  ENNReal.toReal_pos hs (measure_ne_top μ _)

theorem Design.const (h : Design μ) (c : ℝ) : treated μ (fun _ => c) = c := by
  rw [treated,setIntegral_const,smul_eq_mul,mul_div_cancel_left₀ _ (realPos h.active).ne']

namespace Study

def ate (M : Study Ω) (μ : Measure ℝ) (d : ℝ) := treated μ (M.att d)
def diagonal (M : Study Ω) (d : ℝ) := M.att d d
def parallel (M : Study Ω) (μ : Measure ℝ) := ∀ᵐ g ∂μ, M.path 0 g = M.own 0
def strong (M : Study Ω) (μ : Measure ℝ) :=
  ∀ᵐ d ∂μ.restrict pos, M.own d = treated μ (M.path d)

theorem Regular.atom (h : M.Regular μ) {d : ℝ} (hd : μ {d} ≠ 0) :
    localMean (M.law μ) {d} = M.own d := by
  have eq : EqOn M.own (fun _ => M.own d) {d} := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
  rw [h.average (measurableSet_singleton _),
    setIntegral_congr_fun (measurableSet_singleton _) eq,
    setIntegral_const,smul_eq_mul,mul_div_cancel_left₀ _ (realPos hd).ne']

theorem Regular.baseline (h : M.Regular μ) (s : Design μ) : control (M.law μ) = M.own 0 :=
  h.atom s.atom

theorem Regular.diagonalGain (h : M.Regular μ) :
    ∀ᵐ g ∂μ, M.diagonal g = ∫ u, M.post g (g,u) - M.post 0 (g,u) ∂M.K g := by
  have hd := ((Measure.integrable_compProd_iff
    h.actual.aestronglyMeasurable).mp h.actual).1
  have hz := ((Measure.integrable_compProd_iff
    (h.fixed 0).aestronglyMeasurable).mp (h.fixed 0)).1
  filter_upwards [hd,hz] with g a b
  change (∫ u, M.realized (g,u) ∂M.K g) - (∫ u, M.change 0 (g,u) ∂M.K g) = _
  rw [← integral_sub a b]
  simp [realized,change]

theorem Regular.population (h : M.Regular μ) (d : ℝ) :
    M.ate μ d = (∫ z in pos ×ˢ (univ : Set Ω),
      M.post d z - M.post 0 z ∂(μ ⊗ₘ M.K)) / μ.real pos := by
  have hi : Integrable (fun z => M.post d z - M.post 0 z) (μ ⊗ₘ M.K) := by
    have eq : M.change d - M.change 0 = fun z => M.post d z - M.post 0 z := by
      ext z; simp [change]
    rw [← eq]
    exact (h.fixed d).sub (h.fixed 0)
  rw [ate,treated,Measure.setIntegral_compProd posMeas MeasurableSet.univ hi.integrableOn]
  simp only [Measure.restrict_univ]
  exact congrArg (· / μ.real pos) (integral_congr_ae (ae_restrict_of_ae (h.effect d)))

theorem Regular.ordinary (h : M.Regular μ) (s : Design μ) (pt : M.parallel μ) :
    M.diagonal =ᵐ[μ] fun d => M.own d - control (M.law μ) := by
  filter_upwards [pt] with d hd
  rw [h.baseline s,diagonal,att,hd]
  rfl

theorem Regular.atePath (h : M.Regular μ) (s : Design μ) (pt : M.parallel μ) (d : ℝ) :
    M.ate μ d = treated μ (M.path d) - control (M.law μ) := by
  have a : treated μ (M.path 0) = M.own 0 := by
    apply Eq.trans _ (s.const (M.own 0))
    exact congrArg (· / μ.real pos) (integral_congr_ae (ae_restrict_of_ae pt))
  rw [h.baseline s,← a,ate,treated,treated,treated]
  unfold att
  rw [integral_sub (h.pathInt d).integrableOn (h.pathInt 0).integrableOn,sub_div]

theorem Regular.strongID (h : M.Regular μ) (s : Design μ) (pt : M.parallel μ)
    (sp : M.strong μ) : M.ate μ =ᵐ[μ.restrict pos] M.diagonal := by
  filter_upwards [sp,ae_restrict_of_ae (h.ordinary s pt)] with d hd e
  rw [h.atePath s pt,e,hd]
end Study

end
end CausalEconometrics.ContinuousDiD
