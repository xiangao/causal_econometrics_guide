import CausalEconometricsLean.Discovery
import CausalEconometricsLean.MAGRoot

namespace CausalEconometrics.LatentDiscovery

private def vertices := [1,2,3,4,5,6,7,8]
private def observed := [1,2,4,5,7,8]
private def arrows := [(1,5),(1,8),(1,3),(2,4),(3,7),(3,8),(4,5),(4,7),(5,7),(6,7),(7,8)]
private def edge (a b : Nat) := arrows.contains (a,b)

/-- Enumerate all orientations in the order of the chapter's generating edges. -/
private def orientations : List (Nat × Nat) → List (List (Nat × Nat))
  | [] => [[]]
  | (u,v) :: rest => (orientations rest).flatMap fun g => [(u,v)::g,(v,u)::g]

private def unshieldedTriples := vertices.flatMap fun v => vertices.flatMap fun u =>
  vertices.filterMap fun w =>
    if u < w && (edge u v || edge v u) && (edge w v || edge v w) &&
        !(edge u w || edge w u) then some (u,v,w) else none

private def isCollider (g : List (Nat × Nat)) (t : Nat × Nat × Nat) :=
  g.contains (t.1,t.2.1) && g.contains (t.2.2,t.2.1)

/-- Remove edges into sinks. Eight rounds exhaust every acyclic graph
on these eight vertices; a directed cycle survives every round. -/
private def pruneSinks : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, g => g
  | n+1, g => pruneSinks n (g.filter fun e => g.any fun f => e.2 == f.1)

/- Exact reversals relative to the generating DAG, among orientations
with the same unshielded colliders that pass the sink-removal check. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem seededOrientationClass :
    let triples := unshieldedTriples
    let compatible := (orientations arrows).filter fun g =>
      (triples.all fun t => isCollider g t == isCollider arrows t) && (pruneSinks 8 g).isEmpty
    compatible.map (fun g => arrows.filter fun e => !(g.contains e)) =
      [[],[(1,3)],[(2,4)],[(1,3),(2,4)]] := by decide +kernel

/-- On the chapter's full simulation DAG, the unshielded colliders
orient eight edges. R2 supplies the ninth, X3 → X8, via X7. -/
theorem seededPCForcedDirections :
    let adjacent := fun a b => edge a b || edge b a
    let seed := fun a b => unshieldedTriples.any fun t =>
      (t.1 == a || t.2.2 == a) && t.2.1 == b && isCollider arrows t
    let derived := Discovery.PCOrientation (fun a b => seed a b = true)
      (fun a b => adjacent a b = true)
      (fun a b c => a ≠ c ∧ adjacent a c = false ∧
        ¬ (edge a b = true ∧ edge c b = true))
    ∀ e ∈ arrows.filter (fun e => e != (1,3) && e != (2,4)), derived e.1 e.2 := by
  intro adjacent seed derived
  change ∀ e ∈ [(1,5),(1,8),(3,7),(3,8),(4,5),(4,7),(5,7),(6,7),(7,8)], derived e.1 e.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  have direct {a b} (h : seed a b = true) : derived a b := .seed h
  have via : derived 3 8 := .r2 (direct (a := 3) (b := 7) (by decide))
    (direct (a := 7) (b := 8) (by decide)) (by decide)
  exact ⟨direct (by decide),direct (by decide),direct (by decide),via,
    direct (by decide),direct (by decide),direct (by decide),direct (by decide),direct (by decide)⟩

/-- A collider is active if it or a descendant is conditioned on. Following
at most seven directed edges covers every descendant in this eight-node DAG. -/
private def activatedIn (nodes : List Nat) (arc : Nat → Nat → Bool) (s : List Nat) : Nat → Nat → Bool
  | 0, x => s.contains x
  | n+1, x => s.contains x || nodes.any (fun y => arc x y && activatedIn nodes arc s n y)

/-- Enumerate simple paths, checking the collider rule at each interior node. -/
private def openPathIn (nodes : List Nat) (arc : Nat → Nat → Bool) (s : List Nat) (target : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, x => x == target
  | n+1, seen, x => x == target || nodes.any (fun y =>
      (arc x y || arc y x) && !(seen.contains y) &&
      (match seen with
       | [] => true
       | prev :: _ => if arc prev x && arc y x then activatedIn nodes arc s 7 x else !(s.contains x)) &&
      openPathIn nodes arc s target n (x :: seen) y)

private abbrev openPath := openPathIn vertices edge
private abbrev activated := activatedIn vertices edge

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

private def adjacent (a b : Nat) :=
  (subsets (observed.filter (fun x => x != a && x != b))).all
    (fun s => openPath s b 7 [] a)

/- Chapter 22's exact observed MAG skeleton, obtained by checking every
eligible conditioning set against the generated full DAG. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem observedSkeleton :
    (observed.flatMap (fun a => (observed.filter (fun b => a < b && adjacent a b)).map (a, ·))) =
    [(1,5),(1,7),(1,8),(2,4),(4,5),(4,7),(4,8),(5,7),(5,8),(7,8)] := by
  decide +kernel

/-- In the seeded example every adjacent observed pair has a strict
ancestral ordering in the generating DAG. Hence the ancestral projection
has no bidirected edges, even though two variables are latent. This does
not assert that all these directions are invariant in the observed PAG. -/
theorem projectedAncestry :
    ((observed.flatMap (fun a => (observed.filter (fun b => a < b && adjacent a b)).map (a, ·))).all
      (fun (a,b) => activated [b] 7 a && !(activated [a] 7 b))) = true := by
  rw [observedSkeleton]
  decide +kernel

/- The directed graph supplied by the verified skeleton and ancestry
preserves the entire observed separation model for this example. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem projectionSeparations :
    let projected := [(1,5),(1,7),(1,8),(2,4),(4,5),(4,7),(4,8),(5,7),(5,8),(7,8)]
    (observed.all fun a => observed.all fun b => a >= b ||
      (subsets (observed.filter (fun x => x != a && x != b))).all fun s =>
        openPath s b 7 [] a ==
          openPathIn observed (fun x y => projected.contains (x,y)) s b 5 [] a) = true := by
  decide +kernel

/-- X7 to X8: after deleting arrows out of X7, the hidden common cause
X3 keeps a path open under all observed conditioning sets. Interpreting
the projected arrows as a causally sufficient DAG would give a different
adjustment conclusion despite the agreement of observational separations. -/
theorem hiddenBackdoorSevenEight :
    let candidates := subsets [1,2,4,5]
    let projected := [(1,5),(1,7),(1,8),(2,4),(4,5),(4,7),(4,8),(5,7),(5,8),(7,8)]
    (candidates.all fun s =>
      openPathIn vertices (fun x y => x != 7 && edge x y) s 8 7 [] 7) = true ∧
    openPathIn observed (fun x y => x != 7 && projected.contains (x,y))
      [1,4,5] 8 5 [] 7 = false := by
  decide +kernel

/-- X4 is connected to X7, and deleting the treatment effect blocks
every marginal path from X4 to X8 in the generating DAG. In the observed
ancestral projection a direct edge still connects X4 and X8. -/
theorem instrumentFourForSevenEight :
    openPath [] 7 7 [] 4 = true ∧
    openPathIn vertices (fun x y => edge x y && !(x == 7 && y == 8)) [] 8 7 [] 4 = false ∧
    adjacent 4 8 = true := by
  decide +kernel

/-- In the generating graph, X2 reaches the treatment X7. Removing the
effect edge separates it from X8. Conditioning on X4 already separates X2
from both endpoints, so X2 supplies no additional conditional first stage. -/
theorem upstreamInstrumentTwo :
    openPath [] 7 7 [] 2 = true ∧
    openPathIn vertices (fun x y => edge x y && !(x == 7 && y == 8)) [] 8 7 [] 2 = false ∧
    openPath [4] 7 7 [] 2 = false ∧ openPath [4] 8 7 [] 2 = false := by
  decide +kernel

/-- Zero partial covariances given X4 force the two marginal IV ratios
to agree, regardless of whether the X4 exclusion restriction holds. -/
theorem upstreamInstrumentRatio (v4 c24 c27 c28 c47 c48 : ℝ)
    (variance : v4 ≠ 0) (firstTwo : c27 ≠ 0) (firstFour : c47 ≠ 0)
    (partialSeven : c27 = c24*c47/v4) (partialEight : c28 = c24*c48/v4) :
    c28/c27 = c48/c47 := by
  apply (div_eq_div_iff firstTwo firstFour).2
  rw [partialSeven, partialEight]
  field_simp
  ring

/- Reversing just the final arrow in the observed projection preserves all
pairwise separations. Both candidate graphs are DAGs: X7 and X8 are last
in a topological ordering, and exchanging their order suffices. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem ambiguousSevenEight :
    let common := [(1,5),(1,7),(1,8),(2,4),(4,5),(4,7),(4,8),(5,7),(5,8)]
    let forward := (7,8) :: common
    let reverse := (8,7) :: common
    (observed.all fun a => observed.all fun b => a >= b ||
      (subsets (observed.filter (fun x => x != a && x != b))).all fun s =>
        openPathIn observed (fun x y => forward.contains (x,y)) s b 5 [] a ==
        openPathIn observed (fun x y => reverse.contains (x,y)) s b 5 [] a) = true := by
  decide +kernel

/-- After projecting out X1, X4 and X5, let t and u denote residual X7
and hidden X3. The residual outcome equation and orthogonality of its noise
give the omitted-variable component of the observed adjustment slope. -/
theorem hiddenAdjustmentSlope {I : Type*} [Fintype I] (w t u y e : I → ℝ)
    (effect hidden : ℝ) (eqn : ∀ i, y i = effect*t i + hidden*u i + e i)
    (orthogonal : ∑ i, w i*t i*e i = 0) (variation : (∑ i, w i*t i^2) ≠ 0) :
    (∑ i, w i*t i*y i)/(∑ i, w i*t i^2) - effect =
      hidden*(∑ i, w i*t i*u i)/(∑ i, w i*t i^2) := by
  have numerator : (∑ i, w i*t i*y i) =
      effect*(∑ i, w i*t i^2) + hidden*(∑ i, w i*t i*u i) := by
    rw [← add_zero (effect*_ + hidden*_), ← orthogonal]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eqn]
    ring
  rw [numerator]
  field_simp
  ring

/-- Conditional on the shared parents, the two Gaussian orientations agree
pointwise on the data. Intervening on X7 changes the forward outcome mean
by cov/v7 per unit and leaves the reverse outcome mean fixed. -/
theorem sevenEightObservationalWitness (v7 v8 cov m7 m8 : ℝ)
    (h7 : 0 < v7) (h8 : 0 < v8) (pd : cov^2 < v7*v8) (associated : cov ≠ 0) :
    let density := fun z v : ℝ => Real.exp (-(Real.log (2*Real.pi) + Real.log v + z^2/v)/2)
    let forwardMean := fun t => m8 + cov/v7*(t-m7)
    let reverseMean := fun _ : ℝ => m8
    (∀ x y, density (x-m7) v7 * density (y-forwardMean x) (v8-cov^2/v7) =
      density (y-m8) v8 * density ((x-m7)-cov/v8*(y-m8)) (v7-cov^2/v8)) ∧
      forwardMean 1 - forwardMean 0 ≠ reverseMean 1 - reverseMean 0 := by
  intro density forwardMean reverseMean
  constructor
  · intro x y
    have residual : y-forwardMean x = (y-m8)-cov/v7*(x-m7) := by dsimp [forwardMean]; ring
    rw [residual]
    exact CausalEconometrics.Discovery.coveredGaussianDensity _ _ _ _ _ h7 h8 pd
  · dsimp [forwardMean, reverseMean]
    simpa [mul_sub] using div_ne_zero associated h7.ne'

/-- Two independent hidden inputs can both affect treatment and outcome
while their contributions to linear regression bias cancel. The four
equiprobable states have treatment mean zero, so the ratio is the OLS slope. -/
theorem cancellingHiddenCauses (β : ℝ) :
    let x := fun (u v : ℝ) => u + v
    let y := fun u v => β * x u v + u - v
    let total := fun (f : ℝ → ℝ → ℝ) => f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)
    total x = 0 ∧ total (fun u v => x u v ^ 2) = 8 ∧
      total (fun u v => x u v * y u v) / total (fun u v => x u v ^ 2) = β := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  · ring

open Discovery.GES Projection

/-- X6 has one child, X7, and no parents. Suppressing its only edge
preserves every separation between the other variables. -/
theorem hiddenRootSix {x y : ℕ} (nx : x ≠ 6) (ny : y ≠ 6) (S : Set ℕ) :
    let g := fun i j => edge i j = true
    Cut g S x y ↔ Cut (silence g 6) S x y := by
  intro g
  apply singleChildRoot (c := 7) _ _ nx ny
  · intro i
    simp [g,edge,arrows,List.contains_iff]
  intro i h
  simpa [g,edge,arrows,List.contains_iff] using h

end CausalEconometrics.LatentDiscovery
