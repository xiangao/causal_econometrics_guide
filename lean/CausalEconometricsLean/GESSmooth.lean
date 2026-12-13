import CausalEconometricsLean.GESCorrelation

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Matrix Filter
open scoped Classical Topology
variable [Fintype V] {S : V → V → ℝ}

theorem entry (i j : V) : DifferentiableAt ℝ (fun T : V → V → ℝ => T i j) S := by
  have h : DifferentiableAt ℝ (fun T : V → V → ℝ => T i) S :=
    differentiableAt_apply _ _
  exact (differentiableAt_apply (𝕜 := ℝ) j (S i)).comp S h

theorem minorDiff {I : Type*} [Fintype I] [DecidableEq I]
    (A : (V → V → ℝ) → Matrix I I ℝ)
    (diff : ∀ i j, DifferentiableAt ℝ (fun T : V → V → ℝ => A T i j) S) :
    DifferentiableAt ℝ (fun T : V → V → ℝ => (A T).det) S := by
  simp only [det_apply']
  apply DifferentiableAt.sum
  intro σ _
  apply DifferentiableAt.const_mul
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (diff _ _).mul ih

theorem principalDiff (P : Finset V) :
    DifferentiableAt ℝ (fun T : V → V → ℝ => covarianceMinor T P) S :=
  minorDiff (fun T : V → V → ℝ => block T P) (fun i j => entry i.val j.val)

theorem invDiff (s : Regular S) (P : Finset V) (i j : P) :
    DifferentiableAt ℝ (fun T : V → V → ℝ => (block T P)⁻¹ i j) S := by
  simp only [inv_def, Ring.inverse_eq_inv,smul_apply,smul_eq_mul,adjugate_apply]
  refine ((principalDiff (S := S) P).inv (s.2 P).ne').mul ?_
  apply minorDiff
  intro k l
  by_cases e : k = j
  · subst k
    simp only [updateRow_self]
    exact differentiableAt_const _
  simp only [updateRow_ne e]
  exact entry k.val l.val

theorem condDiff (s : Regular S) (P : Finset V) (i j : V) :
    DifferentiableAt ℝ (fun T : V → V → ℝ => condCov T P i j) S := by
  unfold condCov
  refine (entry (S := S) i j).sub ?_
  apply DifferentiableAt.sum
  intro k _
  refine DifferentiableAt.mul ?_ (entry (S := S) k.val j)
  exact DifferentiableAt.sum fun (l : P) _ => (entry (S := S) i l.val).mul (invDiff s P l k)

theorem corrDiff (s : Regular S) (q : Query V) (h : Legal q) :
    DifferentiableAt ℝ (fun T : V → V → ℝ => partialCorr T q) S := by
  obtain ⟨i,j,P⟩ := q
  have p := mul_pos (s.residual (show i ∉ P from h.2.1)) (s.residual (show j ∉ P from h.2.2))
  change DifferentiableAt ℝ (fun T : V → V → ℝ =>
    condCov T P i j / Real.sqrt (condCov T P i i * condCov T P j j)) S
  simp only [div_eq_mul_inv]
  have d := ((condDiff s P i i).mul (condDiff s P j j)).sqrt p.ne'
  exact (condDiff s P i j).mul (d.inv (Real.sqrt_pos.mpr p).ne')

end CausalEconometrics.Discovery.GES
