import ProfileInference.CoxStable

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {f g : (J → ℝ) → ℝ}
  {Λ : Measure ℝ}

theorem projectSquare (x : ℕ → J → ℝ) (n : ℕ) (d : J → ℝ) :
    scoreMean n (fun i => (lin (x i) d)^2) =
      ∑ j, d j * ∑ k, (scoreMean n (fun i => x i j*x i k))*d k := by
  have e (i) : (lin (x i) d)^2 = ∑ j, ∑ k, d j*(x i j*x i k*d k) := by
    simp only [sq,lin,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [scoreMean,e,div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

namespace Regular
variable (h : D.Regular P τ) (m : D.Moments P b) (data : Sample μ P U)
  (law : D.Hazard P τ b Λ)
include h m data law

theorem agreement : D.Matches μ U (fun _ _ _ => 0) b (D.information P b) := by
  intro d
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr
    (fun k => h.entrySquare m data law j k))] with ω a
  have q := tendsto_finsetSum univ fun j _ => (tendsto_finsetSum univ fun k _ =>
    (a j k).mul_const (d k)).const_mul (d j)
  apply q.congr
  intro n
  simp only [second,entry,byRow]
  exact (projectSquare (fun i => D.component (fun t => U t ω) (fun _ => 0) n i b) n d).symm

variable [DecidableEq J] {T : ℕ → Ω → J → ℝ} [IsProbabilityMeasure μ]
  (fit : D.Solution μ U (fun _ _ _ => 0) b T)
  (order : D.SequentialLaw μ U (fun _ _ _ => 0) b)
  (rank : (D.information P b).det ≠ 0)
include fit order rank

theorem normal (j : J) :
    TendstoInDistribution (statistic T b j) atTop id (fun _ => μ)
      (gaussianReal 0 ((D.information P b)⁻¹ j j).toNNReal) :=
  fit.normal order (h.agreement m data law) (h.stable m data) rank (D.symmetric P b) j

theorem interval (j : J) (p : 0 < (D.information P b)⁻¹ j j) (z : ℝ) (hz : 0 ≤ z) :
    let s := D.standardError U (fun _ _ _ => 0) T j
    Tendsto (fun n => μ {ω | exp (b j) ∈ Set.Icc
      (exp (T n ω j - z * s n ω)) (exp (T n ω j + z * s n ω))})
        atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  (fit.interval order (h.agreement m data law) (h.stable m data) rank
    (D.symmetric P b) j p z hz).2

end Regular
end Design

end
end CausalEconometrics.Cox
