import CausalEconometricsLean.GESPivot

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {W : Finset V}

def Initial (W : Finset V) (t : V → ℕ) :=
  ∀ ⦃a b⦄, t a ≤ t b → b ∈ W → a ∈ W

def Last (W : Finset V) (t : V → ℕ) (y : V) :=
  y ∈ W ∧ ∀ ⦃v⦄, v ∈ W → t v ≤ t y

/-- Choose a child that reaches the earliest target-order descendant.
No other parent of that child may be below y in the current DAG. -/
structure Choice (g : Graph V) (W : Finset V) (t : V → ℕ) (y z : V) : Prop where
  child : g y z
  inside : z ∈ W
  clear : ∀ ⦃i⦄, g i z → i ≠ y → ¬ ReflTransGen g y i
  first : ∀ ⦃w⦄, w ∈ W → ReflTransGen g y w →
    ∃ d, t d ≤ t w ∧ ReflTransGen g z d

theorem choose (ord : Ordered g r) (closed : Closed g W)
    (last : Last W t y) (inj : Function.Injective t) (child : ∃ c ∈ W, g y c) :
    ∃ z, Choice g W t y z := by
  classical
  let D := W.filter (ReflTransGen g y)
  obtain ⟨d,hd,low⟩ := D.exists_min_image t
    ⟨y,Finset.mem_filter.mpr ⟨last.1,.refl⟩⟩
  obtain ⟨dw,yd⟩ := Finset.mem_filter.mp hd
  have ne : y ≠ d := by
    rintro rfl
    obtain ⟨c,cw,e⟩ := child
    exact (ord e).ne (congrArg r (inj (le_antisymm
      (low c (Finset.mem_filter.mpr ⟨cw,.single e⟩)) (last.2 cw))))
  obtain ⟨c,yc,cd⟩ := yd.cases_head.resolve_left ne
  let C := W.filter (fun i => g y i ∧ ReflTransGen g i d)
  obtain ⟨z,hz,early⟩ := C.exists_min_image r
    ⟨c,Finset.mem_filter.mpr ⟨closed.ancestor cd dw,yc,cd⟩⟩
  obtain ⟨zw,yz,zd⟩ := Finset.mem_filter.mp hz
  refine ⟨z,yz,zw,?_,fun w hw yw => ⟨d,low w (Finset.mem_filter.mpr ⟨hw,yw⟩),zd⟩⟩
  intro i iz iy yi
  obtain ⟨v,yv,vi⟩ := yi.cases_head.resolve_left iy.symm
  have vd := (vi.tail iz).trans zd
  exact (not_lt_of_ge (early v (Finset.mem_filter.mpr ⟨closed.ancestor vd dw,yv,vd⟩)))
    ((ord.le vi).trans_lt (ord iz))

theorem Choice.acyclic (pick : Choice g W t y z) (ord : Ordered g r) :
    DAG (pad g y z) := by
  classical
  let s := fun i => if ReflTransGen g y i then r i + r z + 1 else r i
  have keep {i j} (e : g i j) : s i < s j := by
    have lt := ord e
    unfold s
    split_ifs with h k
    · omega
    · exact (k (h.tail e)).elim
    · omega
    · omega
  refine ⟨s,?_⟩
  rintro i j (e|⟨rfl,p⟩|⟨rfl,ne,p⟩)
  · exact keep e
  · exact (keep p).trans (keep pick.child)
  · have lt := ord p
    simp only [s,if_neg (pick.clear p ne),if_pos (ReflTransGen.refl : ReflTransGen g j j)]
    omega

end CausalEconometrics.Discovery.GES
