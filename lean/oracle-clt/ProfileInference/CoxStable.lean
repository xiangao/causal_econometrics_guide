import ProfileInference.CoxMoments

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {f g : (J → ℝ) → ℝ}
  {Λ : Measure ℝ}

structure Moments (D : Design Z J) (P : Measure Z) (b : J → ℝ) : Prop where
  one : D.Mark P b (fun _ => 1)
  single : ∀ j, D.Mark P b (fun x => x j)
  pair : ∀ j k, D.Mark P b (fun x => x j*x k)

def information (D : Design Z J) (P : Measure Z) (b : J → ℝ) : Matrix J J ℝ :=
  Matrix.of fun j k => D.firstMoment P b (fun x => x j*x k) -
    D.pairMoment P b (fun x => x j) (fun x => x k)

theorem swap (D : Design Z J) (P : Measure Z) (b : J → ℝ) (f g : (J → ℝ) → ℝ) :
    D.pairMoment P b f g = D.pairMoment P b g f := by
  simp only [pairMoment,mul_comm]

theorem symmetric (D : Design Z J) (P : Measure Z) (b : J → ℝ) :
    (D.information P b).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply,information,Matrix.of_apply]
  rw [swap D P b (fun x => x k) (fun x => x j)]
  simp only [mul_comm]

namespace Regular
variable (h : D.Regular P τ) (m : D.Moments P b) (data : Sample μ P U)
include h m data

theorem entryInfo (j k : J) :
    ∀ᵐ ω ∂μ, ∀ c : ℕ → J → ℝ, Tendsto c atTop (𝓝 b) →
      Tendsto (fun n => D.computed U (fun _ _ _ => 0) n ω (c n) j k) atTop
        (𝓝 (D.information P b j k)) := by
  filter_upwards [h.firstLimit (m.pair j k) data m.one,
    h.pairLimit (m.single j) data m.one (m.single k)] with ω a d
  intro c l
  apply ((a c l).sub (d c l)).congr
  intro n
  simp only [computed,hessian,Matrix.of_apply,scoreMean,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold rowInfo
  split <;> simp [cross,sampleAvg]

theorem stable : D.Stable μ U (fun _ _ _ => 0) b (D.information P b) := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr
    (fun k => h.entryInfo m data j k))] with ω a
  intro c l
  exact tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (fun k => a j k c l))

theorem entrySquare (law : D.Hazard P τ b Λ) (j k : J) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scoreMean n (fun i =>
      D.component (fun t => U t ω) (fun _ => 0) n i b j *
      D.component (fun t => U t ω) (fun _ => 0) n i b k)) atTop
        (𝓝 (D.information P b j k)) := by
  filter_upwards [h.rawLimit (m.pair j k) data law,
    h.mixedLimit (m.single j) data m.one law (m.single k),
    h.mixedLimit (m.single k) data m.one law (m.single j),
    h.pairLimit (m.single j) data m.one (m.single k)] with ω a s t v
  rw [D.swap P b (fun x => x k) (fun x => x j)] at t
  have q := ((a.sub s).sub t).add (v (fun _ => b) tendsto_const_nhds)
  rw [sub_add_cancel] at q
  apply q.congr
  intro n
  simp only [scoreMean,← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [component,sampleAvg,gate,Function.comp_apply]
  split <;> ring

end Regular
end Design

end
end CausalEconometrics.Cox
