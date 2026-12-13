import ProfileInference.CountUnit

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Unit
variable {I T : Type} [Fintype I] [Fintype T] [Nonempty I] [Nonempty T]

theorem finiteUnit (y : I → T → ℝ) :
    (∃ a b, Optimal y a b) ↔ (∀ i, 0 < ∑ t, y i t) ∧ (∀ t, 0 < ∑ i, y i t) := by
  constructor
  · rintro ⟨a,b,h⟩
    constructor
    · intro i
      rw [← row h]
      exact sum_pos (fun _ _ => exp_pos _) univ_nonempty
    intro t
    rw [← column h]
    exact sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rintro ⟨r,c⟩
  let m := ∑ i, ∑ t, y i t
  have mp : 0 < m := sum_pos (fun i _ => r i) univ_nonempty
  let a := fun i => log ((∑ t, y i t) / m)
  let b := fun t => log (∑ i, y i t)
  have e (i : I) (t : T) : exp (a i + b t) =
      ((∑ s, y i s) / m) * (∑ j, y j t) := by
    unfold a b
    rw [exp_add,exp_log (div_pos (r i) mp),exp_log (c t)]
  refine ⟨a,b,optimum ?_ ?_⟩
  · intro i
    simp only [e,← mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun t i => y i t)]
    exact div_mul_cancel₀ _ mp.ne'
  intro t
  simp only [e,← sum_mul,← sum_div]
  rw [show ∑ i, ∑ t, y i t = m from rfl,div_self mp.ne',one_mul]

end Unit

namespace Reference
variable {G T : Type} {C : Reference G T} {F : C.Fit}
variable {I : Type} [Fintype I] [Fintype G] [Fintype T]

def unitCost (y : G → I → T → ℝ) (u : G → I → ℝ) (F : C.Fit) :=
  ∑ g, Unit.cost (y g) (u g) (fun t => F.index (g,t))

def Fit.UnitOptimal (F : C.Fit) (y : G → I → T → ℝ) (u : G → I → ℝ) :=
  ∀ v (Z : C.Fit), unitCost y u F ≤ unitCost y v Z

variable {Y : G → I → T → ℝ} {u : G → I → ℝ}

theorem unitBlocks : F.UnitOptimal Y u ↔
    ∀ g, Unit.Optimal (Y g) (u g) (fun t => F.index (g,t)) := by
  classical
  constructor
  · intro h g a b
    let z := fun k : G × T => if k.1 = g then b k.2 else F.index k
    have e := h (Function.update u g a) (C.encode z)
    rw [unitCost,unitCost,saturated,← sum_erase_add _ _ (mem_univ g),
      ← sum_erase_add _ (fun j => Unit.cost (Y j) (Function.update u g a j)
        (fun t => z (j,t))) (mem_univ g)] at e
    have eq : ∑ j ∈ univ.erase g, Unit.cost (Y j) (Function.update u g a j)
        (fun t => z (j,t)) = ∑ j ∈ univ.erase g, Unit.cost (Y j) (u j)
        (fun t => F.index (j,t)) :=
      sum_congr rfl fun j hj => by simp [z,(mem_erase.mp hj).1]
    rw [eq,add_le_add_iff_left] at e
    simpa [z] using e
  intro h v Z
  exact sum_le_sum fun g _ => h g _ _

theorem unitExists [Nonempty I] [Nonempty T] (C : Reference G T) (Y : G → I → T → ℝ) :
    (∃ (F : C.Fit) (u : G → I → ℝ), F.UnitOptimal Y u) ↔
      ∀ g, (∀ i, 0 < ∑ t, Y g i t) ∧ (∀ t, 0 < ∑ i, Y g i t) := by
  constructor
  · rintro ⟨F,u,h⟩ g
    exact (Unit.finiteUnit _).mp ⟨_,_,unitBlocks.mp h g⟩
  intro h
  choose a b hb using fun g => (Unit.finiteUnit (Y g)).mpr (h g)
  refine ⟨C.encode (fun k => b k.1 k.2),a,unitBlocks.mpr ?_⟩
  rw [saturated]
  exact hb

end Reference

end
end CausalEconometrics.NonlinearDID
