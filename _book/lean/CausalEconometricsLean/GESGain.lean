import CausalEconometricsLean.GESScore

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open scoped Classical
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}

abbrev Query (V : Type*) := V × V × Finset V

def Legal (q : Query V) := q.1 ≠ q.2.1 ∧ q.1 ∉ q.2.2 ∧ q.2.1 ∉ q.2.2

structure Ratios (S : Matrix V V ℝ) (p : Query V → ℝ) : Prop where
  pos : ∀ P, 0 < covarianceMinor S P
  residual : ∀ (x y : V) (P : Finset V), Legal (x,y,P) → 0 < regressionVariance S P y
  interior : ∀ q, Legal q → 0 < 1-(p q)^2
  ratio : ∀ x y P, Legal (x,y,P) →
    regressionVariance S (insert x P) y = regressionVariance S P y * (1-(p (x,y,P))^2)

def Faithful (g : Graph V) (p : Query V → ℝ) :=
  ∀ x y P, Legal (x,y,P) → (p (x,y,P) = 0 ↔ Cut g ↑P x y)

variable [Fintype V] {S : Matrix V V ℝ} {p : Query V → ℝ}

theorem AddEdge.legal (e : AddEdge g h x y) : Legal (x,y,parents g y) := by
  obtain ⟨_,o⟩ := e.dag
  exact ⟨fun p => (o e.edge).ne (congrArg _ p),
    fun a => e.new (member.mp a),fun a => o.noLoop y (e.sub (member.mp a))⟩

theorem scoreGain (s : Ratios S p) (n cost : ℝ) (e : AddEdge g h x y) :
    score S n cost h - score S n cost g =
      -(n/2) * Real.log (1 - (p (x,y,parents g y))^2) - cost := by
  have up : parents h y = insert x (parents g y) := by
    ext i
    simp only [member,Finset.mem_insert,e.spec]
    tauto
  unfold score
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single y]
  · rw [up,Finset.card_insert_of_not_mem (show x ∉ parents g y from e.legal.2.1),
        s.ratio _ _ _ e.legal,Real.log_mul (s.residual _ _ _ e.legal).ne'
          (s.interior _ e.legal).ne']
    push_cast
    ring
  · intro i _ ne
    have eq : parents h i = parents g i := by
      ext j
      simp [member,e.spec,ne]
    rw [eq,sub_self]
  · simp

end CausalEconometrics.Discovery.GES
