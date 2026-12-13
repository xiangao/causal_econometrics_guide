import ProfileInference.CoxPanel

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
namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data

omit data in
theorem finiteHazard (law : D.Hazard P τ b Λ) : IsFiniteMeasure Λ := by
  have e : D.intensity P b (fun _ _ => 1) = D.risk P b := by
    funext t;simp [intensity,risk]
  have p := (law.events (fun _ _ => 1) measurable_const
    (h.gateInt (integrable_const (1:ℝ)))).1
  rw [e] at p
  have i : Integrable (fun _ : ℝ => D.risk P b τ) Λ := by
    apply p.mono' aestronglyMeasurable_const
    filter_upwards [law.horizon] with t l
    rw [Real.norm_eq_abs,abs_of_pos (h.lastPos b)]
    exact h.anti b l
  exact (integrable_const_iff.mp i).resolve_left (h.lastPos b).ne'

omit data [IsProbabilityMeasure P] in
theorem power (d : J → ℝ) (k : ℕ) :
    Integrable (fun z => |lin (D.x z) d|^k) P := by
  have scaled (t : ℝ) : Integrable (fun z => exp (t*lin (D.x z) d)) P := by
    have e (x : J → ℝ) : lin x (t • d) = t*lin x d := by
      simpa [lin] using linear x 0 d t
    have q : D.mass (t • d) = fun z => exp (t*lin (D.x z) d) := funext fun z => by rw [mass,e]
    rw [← q];exact h.mgf _
  apply ((scaled k).add (scaled (-(k:ℝ)))).mono'
    (((h.linMeas d).norm.pow_const k).aestronglyMeasurable.congr
      (Eventually.of_forall fun _ => by simp only [Real.norm_eq_abs]))
  filter_upwards with z
  let u := lin (D.x z) d
  change ‖|u|^k‖ ≤ exp (k*u)+exp (-(k:ℝ)*u)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |u|^k)]
  have l : |u| ≤ exp |u| := by linarith [add_one_le_exp |u|]
  apply (pow_le_pow_left₀ (abs_nonneg _) l k).trans
  rw [← Real.exp_nat_mul]
  rcases le_total 0 u with p|p
  · rw [abs_of_nonneg p];exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos p,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

omit h [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem pull {u : Z → ℝ} (a : Integrable u P) (j : ℕ) : Integrable (u ∘ U j) μ := by
  rw [← (data.law j).map_eq] at a
  exact a.comp_measurable (data.meas j)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem totalInt (n : ℕ) (d : J → ℝ) :
    Integrable (fun ω => totalSize n d (D.panel (draw U ω))) μ := by
  have a := h.power d 1
  simp only [pow_one] at a
  exact integrable_finsetSum _ fun j _ => pull data a j

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem massTotal (n i : ℕ) (b d : J → ℝ) :
    Integrable (fun ω => D.mass b (U i ω)*totalSize n d (D.panel (draw U ω))) μ := by
  have e (z : Z) : D.mass (b+b) z = D.mass b z ^ 2 := by
    simp [mass,lin,mul_add,sum_add_distrib,exp_add,sq]
  have v := pull data (h.mgf (b+b)) i
  simp only [Function.comp_def,e] at v
  simp only [totalSize,mul_sum]
  apply integrable_finsetSum
  intro j _
  have m := (h.linMeas d).comp (data.meas j)
  have ma : Measurable (fun ω => |lin (D.x (U j ω)) d|) := by simpa [Function.comp_def] using m.norm
  apply (v.add (pull data (h.power d 2) j)).mono'
    (((h.massMeas b).comp (data.meas i)).mul ma).aestronglyMeasurable
  filter_upwards with ω
  let a := D.mass b (U i ω)
  let c := |lin (D.x (U j ω)) d|
  change ‖a*c‖ ≤ a^2+c^2
  have p : 0 ≤ a := (exp_pos _).le
  have u : 0 ≤ c := abs_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p u)]
  nlinarith [sq_nonneg (a-c),sq_nonneg a,sq_nonneg c]

end Regular
end Design

end
end CausalEconometrics.Cox
