import CausalEconometricsLean.GraphID

namespace CausalEconometrics.PackageExample

open GraphID

abbrev Edge := Nat × Nat

/-- The appendix uses 0 for A, 1 for M and 2 for Y. The Boolean
records the presence of the shared "U" label on an igraph edge. -/
def tag (e : Edge) : Edge × Bool := (e,decide (e = (0,2) ∨ e = (2,0)))

def links : List Edge := [(0,1),(1,2),(0,2),(2,0)]

/-- Read the tagged edge list in the supplied topological vertex order.
Only reciprocal tagged edges yield a bidirected edge. -/
def decode (vs : List Nat) (es : List (Edge × Bool)) : ADMG :=
  let pairs := vs.product vs
  ⟨vs, pairs.filter (fun e => es.contains (e,false)),
    pairs.filter (fun e => decide (e.1 < e.2) && es.contains (e,true) &&
      es.contains (e.swap,true))⟩

theorem orderInvariant {es fs : List (Edge × Bool)} (h : es.Perm fs) (vs : List Nat) :
    decode vs es = decode vs fs := by
  have eq (t : Edge × Bool) : es.contains t = fs.contains t := by
    simp [Bool.eq_iff_iff,h.mem_iff]
  simp only [decode,eq]

theorem appendixGraph {es : List Edge} (h : es.Perm links) :
    decode [0,1,2] (es.map tag) = frontDoorGraph := by
  rw [orderInvariant (h.map tag)]
  decide

/-- Selecting endpoints rather than edge positions gives the same
identifying expression for every order of the four input rows. -/
theorem appendixExpression {es : List Edge} (h : es.Perm links) :
    let am := Expr.sumOut [2] .joint
    let mediator := Expr.ratio am (.sumOut [1] am)
    let treatment := Expr.ratio (.sumOut [1,2] .joint) (.sumOut [0,1,2] .joint)
    let outcome := Expr.ratio .joint am
    identify (decode [0,1,2] (es.map tag)) 8 [0,1,2] [2] [0] .joint =
      .ok (.sumOut [1] (.product [.product [mediator],
        .sumOut [0] (.product [treatment, outcome])])) := by
  rw [appendixGraph h]
  exact frontDoorExpression

/-- The list of endpoints does not distinguish a direct arrow and a
bidirected edge with the same endpoints. The direct copy needs its own tag. -/
theorem bowNeedsSeparateTags :
    decode [0,2] ([(0,2),(0,2),(2,0)].map tag) = ⟨[0,2],[],[(0,2)]⟩ ∧
    decode [0,2] [((0,2),false),((0,2),true),((2,0),true)] =
      ⟨[0,2],[(0,2)],[(0,2)]⟩ := by decide

end CausalEconometrics.PackageExample
