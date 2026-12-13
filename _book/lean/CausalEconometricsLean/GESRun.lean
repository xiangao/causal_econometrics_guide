import CausalEconometricsLean.GESBackward

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {a b k : Graph V} {f s : Graph V → ℝ}

def Neighbor (a b : Graph V) :=
  DAG a ∧ DAG b ∧ ∃ u v i j, Same u a ∧ Same v b ∧ AddEdge u v i j

def Up (s : Graph V → ℝ) (a b : Graph V) := Neighbor a b ∧ s a < s b
def Down (s : Graph V → ℝ) (a b : Graph V) := Neighbor b a ∧ s a < s b

/-- Local score signs for insertions. A null insertion strictly loses,
so the corresponding deletion is available even late in the search. -/
structure Signs (g : Graph V) (s : Graph V → ℝ) : Prop where
  equiv : Invariant s
  loses : ∀ ⦃a b i j⦄, AddEdge a b i j → Cut g (pa a j) i j → s b < s a
  gains : ∀ ⦃a b i j⦄, AddEdge a b i j → ¬ Cut g (pa a j) i j → s a < s b

/-- Any improving path is allowed. Greedy choices and any resolution
of equal gains among distinct improving moves are included. -/
def Search (s : Graph V → ℝ) (start finish : Graph V) :=
  DAG start ∧ ∃ mid, ReflTransGen (Up s) start mid ∧ (∀ v, ¬ Up s mid v) ∧
    ReflTransGen (Down s) mid finish ∧ (∀ v, ¬ Down s finish v)

theorem insertNeighbor (e : AddEdge a b x y) : Neighbor a b :=
  ⟨e.prior,e.dag,a,b,x,y,Same.refl _,Same.refl _,e⟩

theorem forwardDag (d : DAG a) (path : ReflTransGen (Up s) a b) : DAG b := by
  induction path with
  | refl => exact d
  | tail _ e _ => exact e.1.2.1

variable [Fintype V]

theorem forward (p : Population g f) (dg : DAG g) (localScore : Signs g s)
    (dh : DAG h) (stop : ∀ v, ¬ Up s h v) : f h = f g := by
  obtain ⟨t,ord,inj⟩ := refineOrder dh
  apply (p.characterize dg dh).mpr
  apply transform ord inj dg
  apply forwardFits ord inj
  intro i j k e
  by_contra no
  exact stop k ⟨insertNeighbor e,localScore.gains e no⟩

omit [Fintype V] in
theorem backward (p : Population g f) (localScore : Signs g s)
    (da : DAG a) (best : f a = f g) (path : ReflTransGen (Down s) a b) :
    DAG b ∧ f b = f g := by
  induction path with
  | refl => exact ⟨da,best⟩
  | @tail u v _ e ih =>
    obtain ⟨⟨dv,du,i,j,x,y,iv,ju,add⟩,better⟩ := e
    have improve : s j < s i := by
      rw [localScore.equiv add.dag du ju,localScore.equiv add.prior dv iv]
      exact better
    have sep : Cut g (pa i y) x y := by
      by_contra no
      exact not_lt_of_ge improve.le (localScore.gains add no)
    refine ⟨dv,?_⟩
    rw [← p.equiv add.prior dv iv,(p.neutral add).mpr sep,p.equiv add.dag du ju,ih.2]

theorem recovery (p : Population g f) (dg : DAG g) (localScore : Signs g s)
    (run : Search s a b) : DAG b ∧ Same g b := by
  obtain ⟨da,u,up,stop,down,done⟩ := run
  have du := forwardDag da up
  obtain ⟨db,best⟩ := backward p localScore du (forward p dg localScore du stop) down
  refine ⟨db,?_⟩
  by_contra ne
  obtain ⟨i,j,x,y,same,e,sep⟩ := p.deletion dg db best ne
  apply done i
  refine ⟨⟨e.prior,db,i,j,x,y,Same.refl _,same,e⟩,?_⟩
  rw [← localScore.equiv e.dag db same]
  exact localScore.loses e sep

end CausalEconometrics.Discovery.GES
