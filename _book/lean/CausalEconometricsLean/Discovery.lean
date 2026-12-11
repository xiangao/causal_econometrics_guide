import Mathlib

namespace CausalEconometrics.Discovery

/-- At a positive marginal cell, X independent of Z given Y is equivalent
to each of the chain, fork and reversed-chain factorizations. Inputs are
the corresponding joint and marginal masses of the same distribution. -/
theorem noncolliderFactorizations (xyz xy yz x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (xyz*y = xy*yz) ↔
      xyz = x*(xy/x)*(yz/y) ∧ xyz = y*(xy/y)*(yz/y) ∧
      xyz = z*(yz/z)*(xy/y) := by
  constructor
  · intro h
    constructor
    · field_simp [hx.ne', hy.ne']
      nlinarith
    constructor
    · field_simp [hy.ne']
      nlinarith
    · field_simp [hz.ne', hy.ne']
      nlinarith
  · rintro ⟨_,hf,_⟩
    field_simp [hy.ne'] at hf
    nlinarith

/-- Independent fair binary parents, with their logical OR as the common
effect. Conditional independence fails in the positive-outcome stratum. -/
theorem colliderWitness :
    let mass := fun x y z : Bool => if y == (x || z) then (1/4 : ℚ) else 0
    let parents := fun x z => ∑ y, mass x y z
    (∀ x z, parents x z = (∑ b, parents x b)*(∑ a, parents a z)) ∧
    mass false true false * (∑ a, ∑ b, mass a true b) ≠
      (∑ b, mass false true b)*(∑ a, mass a true false) := by
  decide +kernel

/-- Covariance recolouring used to pass PISA weighted moments to GES.
C is the centered sample covariance and R its upper Cholesky factor.
U is the inverse whitening factor, B the target upper Cholesky factor. -/
theorem recolourCovariance {V : Type*} [Fintype V] [DecidableEq V]
    (C R U B : Matrix V V ℝ) (chol : C = R.transpose * R) (inverse : R * U = 1) :
    (U*B).transpose * C * (U*B) = B.transpose * B := by
  have whiten : U.transpose * R.transpose = 1 := by
    rw [← Matrix.transpose_mul, inverse, Matrix.transpose_one]
  rw [chol, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R U B, inverse, Matrix.one_mul,
    ← Matrix.mul_assoc U.transpose R.transpose B, whiten, Matrix.one_mul]

/-- Kish effective size used in each PC resample: a common rescaling
of the weights has no effect, and effective size cannot exceed row count. -/
theorem kishResample {I : Type*} [Fintype I] (w : I → ℝ) (c : ℝ)
    (hc : c ≠ 0) (positive : 0 < ∑ i, w i ^ 2) :
    (∑ i, c*w i)^2 / (∑ i, (c*w i)^2) = (∑ i, w i)^2 / (∑ i, w i^2) ∧
    (∑ i, w i)^2 / (∑ i, w i^2) ≤ Fintype.card I := by
  constructor
  · simp_rw [mul_pow, ← Finset.mul_sum]
    rw [mul_pow]
    field_simp
    ring
  · apply (div_le_iff₀ positive).2
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)

/-- A faithful noisy binary fork. All three marginal tests reject
independence in the oracle, but conditioning on the common parent
separates the children. Hence a deletion-free level is not a stopping rule. -/
theorem pcStoppingWitness :
    let cell := fun x z y : Bool => ((if x = z then 3 else 1) *
      (if y = z then 3 else 1) / 32 : ℚ)
    let xz := fun x z => ∑ y, cell x z y
    let zy := fun z y => ∑ x, cell x z y
    let xy := fun x y => ∑ z, cell x z y
    (∑ x, ∑ z, ∑ y, cell x z y) = 1 ∧
    (∀ x z y, 0 < cell x z y) ∧
    xz true true ≠ (∑ z, xz true z)*(∑ x, xz x true) ∧
    zy true true ≠ (∑ y, zy true y)*(∑ z, zy z true) ∧
    xy true true ≠ (∑ y, xy true y)*(∑ x, xy x true) ∧
    ∀ x z y, cell x z y*(∑ a, xz a z) = xz x z * zy z y := by
  decide +kernel

/-- An open walk after traversing the edge from p to b. Each internal
noncollider avoids the conditioning set. Each internal collider has itself
or a directed descendant in the set. Endpoints are unrestricted. -/
inductive OpenWalkFrom {V : Type*} (arrow : V → V → Prop) (S : Set V) : V → V → V → Prop where
  | stop (p b) : OpenWalkFrom arrow S p b b
  | step {p b c y} : (arrow b c ∨ arrow c b) →
      ((arrow p b ∧ arrow c b ∧ ∃ d ∈ S, Relation.ReflTransGen arrow b d) ∨
       (¬ (arrow p b ∧ arrow c b) ∧ b ∉ S)) →
      OpenWalkFrom arrow S b c y → OpenWalkFrom arrow S p b y

/-- Conditioning on all parents of x separates x from every nonparent
nondescendant y. A walk entering a parent blocks there; an open walk
leaving through a child must keep following directed edges. -/
theorem pcParentsSeparate {V : Type*} (arrow : V → V → Prop) (x y : V)
    (acyclic : ∀ v, ¬ Relation.TransGen arrow v v)
    (nonparent : ¬ arrow y x) (nondesc : ¬ Relation.TransGen arrow x y) :
    ¬ ∃ b, (arrow x b ∨ arrow b x) ∧ OpenWalkFrom arrow {v | arrow v x} x b y := by
  have invariant {p b t : V} (walk : OpenWalkFrom arrow {v | arrow v x} p b t) :
      ((arrow p b ∧ Relation.TransGen arrow x b) ∨ (p = x ∧ arrow b x)) →
      Relation.TransGen arrow x t ∨ arrow t x := by
    induction walk with
    | stop => rintro (⟨_, h⟩ | ⟨_, h⟩); exact Or.inl h; exact Or.inr h
    | @step p b c t edge active _ ih =>
      rintro (⟨pb, path⟩ | ⟨rfl, bx⟩)
      · rcases active with ⟨_, _, d, dx, bd⟩ | ⟨nc, _⟩
        · exact (acyclic x ((path.trans_left bd).tail dx)).elim
        · have bc := edge.resolve_right (fun cb => nc ⟨pb, cb⟩)
          exact ih (.inl ⟨bc, path.tail bc⟩)
      · rcases active with ⟨xb, _, _⟩ | ⟨_, outside⟩
        · exact (acyclic _ ((Relation.TransGen.single xb).tail bx)).elim
        · exact (outside bx).elim
  rintro ⟨b, first, walk⟩
  apply (invariant walk (first.elim (fun h => .inl ⟨h, .single h⟩)
    (fun h => .inr ⟨rfl, h⟩))).elim nondesc nonparent

/-- The population PC neighbor-search criterion, allowing extra candidate
neighbors at either endpoint. Each search excludes the opposite endpoint. -/
theorem pcOracleNeighborCriterion {V : Type*} (arrow candidate : V → V → Prop)
    (acyclic : ∀ v, ¬ Relation.TransGen arrow v v)
    (parentsKept : ∀ a b, arrow b a → candidate a b) (x y : V) :
    let survives := fun a b => ∀ S : Set V, (∀ w ∈ S, candidate a w ∧ w ≠ b) →
      ∃ z, (arrow a z ∨ arrow z a) ∧ OpenWalkFrom arrow S a z b
    (survives x y ∧ survives y x) ↔ (arrow x y ∨ arrow y x) := by
  intro survives
  constructor
  · rintro ⟨forward, backward⟩
    by_contra missing
    have rejected {a b : V} (np : ¬ arrow b a) (nd : ¬ Relation.TransGen arrow a b)
        (kept : survives a b) : False := by
      apply pcParentsSeparate arrow a b acyclic np nd
      apply kept {w | arrow w a}
      intro w hw
      exact ⟨parentsKept a w hw, fun eq => np (eq ▸ hw)⟩
    by_cases path : Relation.TransGen arrow x y
    · exact rejected (fun h => missing (.inl h))
        (fun back => acyclic x (path.trans back)) backward
    · exact rejected (fun h => missing (.inr h)) path forward
  · intro edge
    exact ⟨fun _ _ => ⟨y, edge, .stop x y⟩,
      fun _ _ => ⟨x, edge.symm, .stop y x⟩⟩

/-- Oracle PC-stable skeleton recovery. Level k tests size-k subsets of the
neighbors at the start of that level, at both endpoints. Starting with all
distinct pairs, levels through the maximum parent count suffice. -/
theorem pcStableLevels {V : Type*} [Fintype V] [DecidableEq V]
    (arrow : V → V → Prop) [DecidableRel arrow]
    (acyclic : ∀ v, ¬ Relation.TransGen arrow v v)
    (candidate : ℕ → V → V → Prop) (limit : ℕ)
    (initial : ∀ a b, a ≠ b → candidate 0 a b)
    (degree : ∀ a, (Finset.univ.filter (fun w => arrow w a)).card ≤ limit)
    (step : ∀ k a b, candidate (k+1) a b ↔ candidate k a b ∧
      ∀ (u v : V), ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
        ∀ S : Finset V, S.card = k → (∀ w ∈ S, candidate k u w ∧ w ≠ v) →
          ∃ z, (arrow u z ∨ arrow z u) ∧ OpenWalkFrom arrow (↑S) u z v)
    (x y : V) :
    candidate (limit+1) x y ↔ arrow x y ∨ arrow y x := by
  have keep (k : ℕ) (a b : V) (edge : arrow a b ∨ arrow b a) : candidate k a b := by
    induction k with
    | zero =>
      apply initial
      rintro rfl
      exact acyclic a (.single (edge.elim id id))
    | succ k ih =>
      apply (step k a b).2
      refine ⟨ih, ?_⟩
      rintro u v (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) S _ _
      · exact ⟨v, edge, .stop u v⟩
      · exact ⟨v, edge.symm, .stop u v⟩
  refine ⟨?_, keep _ _ _⟩
  intro final
  have prior {k l : ℕ} (h : k ≤ l) : candidate l x y → candidate k x y := by
    induction h with
    | refl => exact id
    | step h ih => exact fun next => ih ((step _ x y).1 next).1
  by_contra missing
  have reject (u v : V) (ends : (u = x ∧ v = y) ∨ (u = y ∧ v = x))
      (np : ¬ arrow v u) (nd : ¬ Relation.TransGen arrow u v) : False := by
    let P := Finset.univ.filter (fun w => arrow w u)
    have stage := prior (Nat.succ_le_succ (degree u)) final
    have walk := ((step P.card x y).1 stage).2 u v ends P rfl (by
      intro w hw
      have parent : arrow w u := (Finset.mem_filter.mp hw).2
      exact ⟨keep _ _ _ (.inr parent), fun eq => np (eq ▸ parent)⟩)
    apply pcParentsSeparate arrow u v acyclic np nd
    simpa [P] using walk
  by_cases path : Relation.TransGen arrow x y
  · exact reject y x (.inr ⟨rfl,rfl⟩) (fun h => missing (.inl h))
      (fun back => acyclic x (path.trans back))
  · exact reject x y (.inl ⟨rfl,rfl⟩) (fun h => missing (.inr h)) path

/-- PC collider identification. For an unshielded triple, any separating
set excludes the middle node exactly when both arrows point into it. -/
theorem pcSeparatorCollider {V : Type*} (arrow : V → V → Prop) (S : Set V) (a b c : V)
    (ab : arrow a b ∨ arrow b a) (bc : arrow b c ∨ arrow c b)
    (separated : ¬ ∃ next, (arrow a next ∨ arrow next a) ∧ OpenWalkFrom arrow S a next c) :
    (arrow a b ∧ arrow c b) ↔ b ∉ S := by
  constructor
  · intro collider hb
    exact separated ⟨b, ab, .step bc (.inl ⟨collider.1, collider.2, b, hb, .refl⟩) (.stop b c)⟩
  · intro hb
    by_contra other
    exact separated ⟨b, ab, .step bc (.inr ⟨other, hb⟩) (.stop b c)⟩

/-- Meek R1: in any completion with the recorded unshielded colliders,
an incoming arrow a→b forces b→c if a,c are nonadjacent and the triple
was not recorded as a collider. -/
theorem meekR1 {V : Type*} (arrow : V → V → Prop) (a b c : V)
    (incoming : arrow a b) (edge : arrow b c ∨ arrow c b)
    (unshielded : ¬ (arrow a c ∨ arrow c a))
    (noCollider : ¬ (arrow a b ∧ arrow c b ∧ ¬ (arrow a c ∨ arrow c a))) :
    arrow b c := by
  rcases edge with h | h
  · exact h
  · exact (noCollider ⟨incoming, h, unshielded⟩).elim

/-- Meek R2, including directed paths longer than two edges. Reversing
the closing adjacency would create a nonempty directed cycle. -/
theorem meekDirectedPath {V : Type*} (arrow : V → V → Prop) (a b : V)
    (acyclic : ∀ x, ¬ Relation.TransGen arrow x x)
    (path : Relation.TransGen arrow a b) (edge : arrow a b ∨ arrow b a) :
    arrow a b :=
  edge.resolve_right (fun back => acyclic a (path.tail back))

/-- Meek R3. Two nonadjacent parents of b both neighbor a. The reverse
orientation b→a would force both parents into a, creating a new collider. -/
theorem meekR3 {V : Type*} (arrow : V → V → Prop) (a b c d : V)
    (acyclic : ∀ x, ¬ Relation.TransGen arrow x x)
    (cb : arrow c b) (db : arrow d b) (ab : arrow a b ∨ arrow b a)
    (ac : arrow c a ∨ arrow a c) (ad : arrow d a ∨ arrow a d)
    (unshielded : ¬ (arrow c d ∨ arrow d c))
    (noCollider : ¬ (arrow c a ∧ arrow d a ∧ ¬ (arrow c d ∨ arrow d c))) :
    arrow a b := by
  apply ab.resolve_right
  intro back
  exact noCollider ⟨meekDirectedPath arrow c a acyclic ((Relation.TransGen.single cb).tail back) ac,
    meekDirectedPath arrow d a acyclic ((Relation.TransGen.single db).tail back) ad, unshielded⟩

/-- Finite derivations by the three orientation rules. The skeleton and
the recorded unshielded noncolliders are fixed during propagation. -/
inductive PCOrientation {V : Type*} (initial adjacent : V → V → Prop)
    (noncollider : V → V → V → Prop) : V → V → Prop where
  | seed {a b} : initial a b → PCOrientation initial adjacent noncollider a b
  | r1 {a b c} : PCOrientation initial adjacent noncollider a b →
      adjacent b c → noncollider a b c → PCOrientation initial adjacent noncollider b c
  | r2 {a b c} : PCOrientation initial adjacent noncollider a b →
      PCOrientation initial adjacent noncollider b c → adjacent a c →
      PCOrientation initial adjacent noncollider a c
  | r3 {a b c d} : PCOrientation initial adjacent noncollider c b →
      PCOrientation initial adjacent noncollider d b → adjacent a b →
      adjacent c a → adjacent d a → noncollider c a d →
      PCOrientation initial adjacent noncollider a b

/-- Every finite sequence of sound R1–R3 steps agrees with every compatible
DAG, including steps whose premises were themselves inferred. -/
theorem pcPropagationSound {V : Type*} {initial adjacent : V → V → Prop}
    {noncollider : V → V → V → Prop} (arrow : V → V → Prop)
    (acyclic : ∀ x, ¬ Relation.TransGen arrow x x)
    (seed : ∀ {a b}, initial a b → arrow a b)
    (edge : ∀ {a b}, adjacent a b → arrow a b ∨ arrow b a)
    (triple : ∀ {a b c}, noncollider a b c →
      ¬ (arrow a c ∨ arrow c a) ∧ ¬ (arrow a b ∧ arrow c b))
    {x y : V} (derived : PCOrientation initial adjacent noncollider x y) : arrow x y := by
  induction derived with
  | seed h => exact seed h
  | r1 _ e t ih =>
    exact meekR1 arrow _ _ _ ih (edge e) (triple t).1
      (fun h => (triple t).2 ⟨h.1, h.2.1⟩)
  | r2 _ _ e ih₁ ih₂ =>
    exact meekDirectedPath arrow _ _ acyclic ((Relation.TransGen.single ih₁).tail ih₂) (edge e)
  | r3 _ _ ab ca da t ih₁ ih₂ =>
    exact meekR3 arrow _ _ _ _ acyclic ih₁ ih₂ (edge ab) (edge ca) (edge da)
      (triple t).1 (fun h => (triple t).2 ⟨h.1, h.2.1⟩)

/-- In the chapter's orientation-sensitive F1, each reversed common edge
moves one TP to both FP and FN. The F1 denominator stays the same.
With the zero-denominator convention the identity also covers empty graphs. -/
theorem orientationPenalty (tp fp fn reversed : ℝ) :
    2*tp/(2*tp+fp+fn) -
      2*(tp-reversed)/(2*(tp-reversed)+(fp+reversed)+(fn+reversed)) =
    2*reversed/(2*tp+fp+fn) := by
  rw [show 2*(tp-reversed)+(fp+reversed)+(fn+reversed) = 2*tp+fp+fn by ring]
  rw [← sub_div]
  ring

/-- At any fixed value of the shared parents, reverse a covered discrete
edge by marginalization and Bayes' rule. Both reversed kernels normalize
and their product recovers each original joint cell. -/
theorem coveredDiscreteReversal {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : A → B → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a b, 0 ≤ q a b)
    (psum : ∑ a, p a = 1) (qsum : ∀ a, ∑ b, q a b = 1)
    (positive : ∀ b, 0 < ∑ a, p a * q a b) :
    let m := fun b => ∑ a, p a * q a b
    let r := fun b a => p a * q a b / m b
    (∑ b, m b) = 1 ∧ (∀ b a, 0 ≤ r b a) ∧ (∀ b, ∑ a, r b a = 1) ∧
      ∀ a b, m b * r b a = p a * q a b := by
  intro m r
  refine ⟨?_, fun b a => div_nonneg (mul_nonneg (hp a) (hq a b)) (positive b).le, ?_, ?_⟩
  · dsimp [m]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, qsum, mul_one]
    exact psum
  · intro b
    dsimp [r]
    rw [← Finset.sum_div]
    exact div_self (positive b).ne'
  · intro a b
    dsimp only [r]
    rw [mul_comm (m b), div_mul_cancel₀ _ (positive b).ne']

/-- Equation 4. After residualizing two nodes against their common
parents, reversing a covered Gaussian edge preserves the sum of their
profile log residual variances. Both orientations add one coefficient. -/
theorem coveredGaussianScore (vx vy cov : ℝ) (hx : 0 < vx) (hy : 0 < vy)
    (nonsingular : cov^2 < vx*vy) :
    Real.log vx + Real.log (vy-cov^2/vx) =
      Real.log vy + Real.log (vx-cov^2/vy) := by
  have left : 0 < vy-cov^2/vx := sub_pos.mpr ((div_lt_iff₀ hx).2 (mul_comm vx vy ▸ nonsingular))
  have right : 0 < vx-cov^2/vy := sub_pos.mpr ((div_lt_iff₀ hy).2 nonsingular)
  rw [← Real.log_mul hx.ne' left.ne', ← Real.log_mul hy.ne' right.ne']
  congr 1
  field_simp
  ring

/-- Center the two Gaussian nodes at their means given their shared parents.
The two possible regression orders give identical normalized joint densities. -/
theorem coveredGaussianDensity (x y vx vy cov : ℝ) (hx : 0 < vx) (hy : 0 < vy)
    (nonsingular : cov^2 < vx*vy) :
    let density := fun z v : ℝ =>
      Real.exp (-(Real.log (2*Real.pi) + Real.log v + z^2/v)/2)
    density x vx * density (y-cov/vx*x) (vy-cov^2/vx) =
      density y vy * density (x-cov/vy*y) (vx-cov^2/vy) := by
  intro density
  have det : vx*vy-cov^2 ≠ 0 := (sub_pos.mpr nonsingular).ne'
  have left : vy-cov^2/vx = (vx*vy-cov^2)/vx := by field_simp; ring
  have right : vx-cov^2/vy = (vx*vy-cov^2)/vy := by field_simp
  have quad : x^2/vx + (y-cov/vx*x)^2/(vy-cov^2/vx) =
      y^2/vy + (x-cov/vy*y)^2/(vx-cov^2/vy) := by
    rw [left, right]
    field_simp [hx.ne', hy.ne', det]
    ring
  dsimp only [density]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith [coveredGaussianScore vx vy cov hx hy nonsingular]

/-- For a covered Gaussian edge with equal forward disturbance variances v,
the reverse root variance and conditional residual variance lie on opposite
sides of v whenever the edge coefficient is nonzero. -/
theorem coveredEqualNoiseDirection (v b : ℝ) (hv : 0 < v) (hb : b ≠ 0) :
    let vy := v + b^2*v
    let cov := b*v
    vy - cov^2/v = v ∧ v - cov^2/vy = v/(1+b^2) ∧
      v - cov^2/vy < v ∧ v < vy := by
  intro vy cov
  have pos : 0 < b^2 := sq_pos_of_ne_zero hb
  have hy : 0 < vy := by dsimp [vy]; positivity
  have reverse : v - cov^2/vy = v/(1+b^2) := by
    field_simp [hy.ne', show 1+b^2 ≠ 0 by positivity]
    dsimp [vy, cov]
    ring
  refine ⟨?_, reverse, ?_, ?_⟩
  · dsimp [vy, cov]
    field_simp
    ring
  · rw [reverse]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [mul_pos hv pos])
  · dsimp [vy]
    linarith [mul_pos pos hv]

/-- Reversing a covered edge increases the sum of residual variances in
a common-variance Gaussian fit. Other nodes retain their parent sets. -/
theorem coveredPooledVarianceGap (v b : ℝ) (hv : 0 < v) (hb : b ≠ 0) :
    let gap := v*(1+b^2) + v/(1+b^2) - 2*v
    gap = v*b^4/(1+b^2) ∧ 0 < gap := by
  intro gap
  have eq : gap = v*b^4/(1+b^2) := by
    dsimp [gap]
    field_simp [show 1+b^2 ≠ 0 by positivity]
    ring
  refine ⟨eq, ?_⟩
  rw [eq]
  have pos : 0 < b^4 := by simpa only [← pow_mul] using sq_pos_of_pos (sq_pos_of_ne_zero hb)
  positivity

open MeasureTheory ProbabilityTheory

/-- For a fixed finite menu of possible independence queries, an adaptive
deterministic search can disagree with its oracle run only when at least
one query answer differs. Both runs use the same search and tie breaking. -/
theorem pcSearchErrorBound {Ω Q G : Type*} [MeasurableSpace Ω] [Fintype Q]
    (P : Measure Ω) (search : (Q → Bool) → G) (oracle : Q → Bool)
    (test : Ω → Q → Bool) :
    P {ω | search (test ω) ≠ search oracle} ≤
      ∑ q, P {ω | test ω q ≠ oracle q} := by
  apply le_trans _ (measure_iUnion_fintype_le P (fun q => {ω | test ω q ≠ oracle q}))
  apply measure_mono
  intro ω fail
  by_contra outside
  apply fail
  apply congrArg search
  funext q
  by_contra wrong
  exact outside (Set.mem_iUnion.mpr ⟨q, wrong⟩)

/-- A direct edge and a mediated path can cancel exactly. Independence
of X from the joint disturbances then yields marginal independence of X
and Y even when every structural coefficient is nonzero. -/
theorem cancellingPathsIndependent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X U V : Ω → ℝ) (a b : ℝ)
    (exog : IndepFun X (fun ω => (U ω, V ω)) μ) :
    let M := fun ω => a*X ω + U ω
    let Y := fun ω => -(a*b)*X ω + b*M ω + V ω
    IndepFun X Y μ := by
  intro M Y
  have eq : Y = (fun z : ℝ × ℝ => b*z.1+z.2) ∘ (fun ω => (U ω, V ω)) := by
    funext ω
    dsimp [Y, M]
    ring
  rw [eq]
  exact exog.comp measurable_id ((measurable_const.mul measurable_fst).add measurable_snd)

/-- Gaussian BIC prefers one additional parent precisely above this
squared partial-correlation threshold. The residual variance ratio for a
one-parent addition is 1 - r², with the other parents held fixed. -/
theorem bicParentThreshold (n old r : ℝ) (hn : 0 < n) (hv : 0 < old)
    (interior : 0 < 1 - r^2) :
    n * Real.log (old * (1-r^2)) + Real.log n < n * Real.log old ↔
      1 - Real.exp (-Real.log n / n) < r^2 := by
  rw [Real.log_mul hv.ne' interior.ne']
  have order := Real.exp_lt_exp (x := Real.log (1-r^2)) (y := -Real.log n / n)
  rw [Real.exp_log interior] at order
  constructor
  · intro h
    have hlog : Real.log (1-r^2) < -Real.log n / n := (lt_div_iff₀ hn).2 (by nlinarith)
    linarith [order.mpr hlog]
  · intro h
    have hlog := (lt_div_iff₀ hn).1 (order.mp (by linarith))
    nlinarith


/-- Reversing a covered edge preserves a topological order (after moving
its child immediately before its parent), adjacencies and unshielded colliders. -/
theorem coveredReversalGraph {V : Type*} [DecidableEq V] (arrow : V → V → Prop)
    (rank : V → ℕ) (ordered : ∀ u v, arrow u v → rank u < rank v)
    (a b : V) (ab : arrow a b)
    (covered : ∀ u, u ≠ a → (arrow u b ↔ arrow u a)) :
    let rev := fun u v => (arrow u v ∧ ¬ (u = a ∧ v = b)) ∨ (u = b ∧ v = a)
    let adjacent := fun (r : V → V → Prop) u v => r u v ∨ r v u
    let collider := fun (r : V → V → Prop) u v w =>
      u ≠ w ∧ r u v ∧ r w v ∧ ¬ adjacent r u w
    (∃ order : V → ℕ, ∀ u v, rev u v → order u < order v) ∧
    (∀ u v, adjacent rev u v ↔ adjacent arrow u v) ∧
    (∀ u v w, collider rev u v w ↔ collider arrow u v w) := by
  intro rev adjacent collider
  have rab := ordered a b ab
  have ne : a ≠ b := fun h => (Nat.ne_of_lt rab) (congrArg rank h)
  have adj (u v : V) : adjacent rev u v ↔ adjacent arrow u v := by
    dsimp [adjacent,rev]
    grind
  refine ⟨⟨fun u => if u = b then 2*rank a else 2*rank u+1, ?_⟩, adj, ?_⟩
  · intro u v edge
    dsimp only
    rcases edge with ⟨uv,keep⟩ | ⟨rfl,rfl⟩
    · have h := ordered u v uv
      by_cases hv : v = b
      · subst v
        have ua : u ≠ a := fun eq => keep ⟨eq,rfl⟩
        have h' := ordered u a ((covered u ua).1 uv)
        split_ifs <;> subst_vars <;> omega
      · split_ifs <;> subst_vars <;> omega
    · simp [ne]
  · intro u v w
    change (u ≠ w ∧ rev u v ∧ rev w v ∧ ¬ adjacent rev u w) ↔ _
    rw [adj]
    dsimp [collider,adjacent,rev]
    grind

/-- Conversely, a single reversal preserving acyclicity and the unshielded
colliders must be covered. -/
theorem reversibleEdgeCovered {V : Type*} (arrow : V → V → Prop)
    (rank : V → ℕ) (ordered : ∀ u v, arrow u v → rank u < rank v)
    (a b : V) (ab : arrow a b) :
    let rev := fun u v => (arrow u v ∧ ¬ (u = a ∧ v = b)) ∨ (u = b ∧ v = a)
    let collider := fun (r : V → V → Prop) u v w =>
      u ≠ w ∧ r u v ∧ r w v ∧ ¬ (r u w ∨ r w u)
    (∃ order : V → ℕ, ∀ u v, rev u v → order u < order v) →
    (∀ u v w, collider rev u v w ↔ collider arrow u v w) →
    ∀ u, u ≠ a → (arrow u b ↔ arrow u a) := by
  rintro rev collider ⟨order,ho⟩ same u ua
  have before := ordered a b ab
  have after := ho b a (Or.inr ⟨rfl,rfl⟩)
  have left := same u b a
  have right := same u a b
  have forward (i j : V) (ij : arrow i j) (other : ¬ (i = a ∧ j = b)) :
      order i < order j := ho i j (Or.inl ⟨ij,other⟩)
  dsimp [collider,rev] at left right
  have ba := ordered b a
  have bu := ordered b u
  have uaRank := ordered u a
  by_cases ub : u = b
  · subst u
    have loop := ordered b b
    grind
  · have au := fun (h : arrow a u) => forward a u h (fun e => ub e.2)
    have ubOrder := fun (h : arrow u b) => forward u b h (fun e => ua e.1)
    grind


/-- Orient every adjacency by an integer rank. Ties on adjacent vertices
are excluded by the compatibility check. -/
def rankArrow {V : Type*} (adj : V → V → Prop) (r : V → ℕ) (u v : V) :=
  adj u v ∧ r u < r v

def matchesColliders {V : Type*} (adj : V → V → Prop) (trip : V → V → V → Prop)
    (r : V → ℕ) :=
  (∀ i j, adj i j → r i ≠ r j) ∧
  ∀ i j k, trip i j k ↔ i ≠ k ∧ ¬ adj i k ∧ rankArrow adj r i j ∧ rankArrow adj r k j

/-- The rank of a vertex can be compressed to the number of vertices with
strictly smaller rank, preserving every comparison including ties. -/
theorem compressDAGRanks {V : Type*} [Fintype V] (r : V → ℕ) :
    ∃ f : V → Fin (Fintype.card V), ∀ u v, f u < f v ↔ r u < r v := by
  classical
  let lower (v : V) := Finset.univ.filter (fun u => r u < r v)
  have strict {u v : V} (h : r u < r v) : lower u ⊂ lower v := by
    apply Finset.ssubset_iff_of_subset (fun w hw => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hw).2 h⟩) |>.2
    exact ⟨u, by simp [lower,h], by simp [lower]⟩
  have bound (u : V) : (lower u).card < Fintype.card V := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2
      ⟨u, Finset.mem_univ _, by simp [lower]⟩
  refine ⟨fun u => ⟨(lower u).card, bound u⟩, ?_⟩
  intro u v
  change (lower u).card < (lower v).card ↔ _
  refine ⟨?_, fun h => Finset.card_lt_card (strict h)⟩
  intro h
  by_contra! le
  have sub : lower v ⊆ lower u := fun w hw => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hw).2 le⟩
  exact (Nat.not_lt_of_ge (Finset.card_le_card sub)) h

/-- Searching all bounded ranks gives exactly the directions common to
all compatible orientations admitting a topological order. -/
theorem exhaustiveOrientationCriterion {V : Type*} [Fintype V]
    (adj : V → V → Prop) (trip : V → V → V → Prop) (x y : V) :
    (∀ f : V → Fin (Fintype.card V), matchesColliders adj trip (fun i => (f i).val) →
      rankArrow adj (fun i => (f i).val) x y) ↔
    (∀ r : V → ℕ, matchesColliders adj trip r → rankArrow adj r x y) := by
  refine ⟨?_, fun h f => h _⟩
  intro check r hr
  obtain ⟨f,hf⟩ := compressDAGRanks r
  have lt (i j : V) : (f i).val < (f j).val ↔ r i < r j := hf i j
  have compatible : matchesColliders adj trip (fun i => (f i).val) := by
    refine ⟨?_, ?_⟩
    · intro i j edge
      rcases lt_or_gt_of_ne (hr.1 i j edge) with h | h
      · exact ((lt i j).2 h).ne
      · exact ((lt j i).2 h).ne'
    · intro i j k
      simpa only [rankArrow, lt] using hr.2 i j k
  exact ⟨(check f compatible).1,(lt x y).1 (check f compatible).2⟩

/-- Every ranked DAG is exactly the orientation of its skeleton given
by that rank, so the bounded search represents arbitrary ranked DAGs. -/
theorem rankedDAGOrientation {V : Type*} (arrow : V → V → Prop) (r : V → ℕ)
    (order : ∀ i j, arrow i j → r i < r j) (i j : V) :
    arrow i j ↔ rankArrow (fun u v => arrow u v ∨ arrow v u) r i j := by
  refine ⟨fun h => ⟨Or.inl h,order i j h⟩, ?_⟩
  rintro ⟨h,lt⟩
  exact h.resolve_right (fun back => (Nat.lt_asymm lt) (order j i back))

/-- Decide whether every extension compatible with the supplied skeleton
and unshielded colliders has the given arrow. For incompatible input the
universal statement is vacuously true. -/
def checkForcedArrow {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (trip : V → V → V → Bool) (x y : V) : Bool := by
  let P := ∀ f : V → Fin (Fintype.card V),
    matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) (fun i => (f i).val) →
    rankArrow (fun i j => adj i j) (fun i => (f i).val) x y
  exact @decide P (by unfold P matchesColliders rankArrow; infer_instance)

theorem checkForcedArrowCorrect {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (trip : V → V → V → Bool) (x y : V) :
    checkForcedArrow adj trip x y = true ↔
      ∀ r : V → ℕ, matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) r →
        rankArrow (fun i j => adj i j) r x y := by
  unfold checkForcedArrow matchesColliders rankArrow
  rw [decide_eq_true_eq]
  exact exhaustiveOrientationCriterion _ _ _ _


/-- Two failed forced-arrow tests certify actual compatible orientations
in both directions, provided the queried pair is an edge of the skeleton. -/
theorem reversibleArrowCheck {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (trip : V → V → V → Bool) (x y : V)
    (xy : adj x y = true) (yx : adj y x = true) :
    (checkForcedArrow adj trip x y = false ∧ checkForcedArrow adj trip y x = false) ↔
    ((∃ r, matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) r ∧
      rankArrow (fun i j => adj i j) r x y) ∧
     (∃ r, matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) r ∧
      rankArrow (fun i j => adj i j) r y x)) := by
  classical
  have one (a b : V) (ab : adj a b = true) (ba : adj b a = true) :
      checkForcedArrow adj trip a b = false ↔
      ∃ r, matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) r ∧
        rankArrow (fun i j => adj i j) r b a := by
    rw [Bool.eq_false_iff, ne_eq, checkForcedArrowCorrect]
    push_neg
    apply exists_congr
    intro r
    constructor
    · rintro ⟨h,no⟩
      exact ⟨h,ba,lt_of_le_of_ne (Nat.le_of_not_gt (fun lt => no ⟨ab,lt⟩)) (h.1 b a ba)⟩
    · rintro ⟨h,back⟩
      exact ⟨h,fun f => Nat.lt_asymm f.2 back.2⟩
  rw [one x y xy yx,one y x yx xy,and_comm]

/-- Starting from the two incoming arrows at each recorded collider, every
R1-R3 derivation passes the exhaustive orientation check on the same data. -/
theorem pcDerivationPassesCheck {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (trip : V → V → V → Bool)
    (symm : ∀ i j, adj i j = adj j i) {x y : V}
    (derived : PCOrientation
      (fun i j => ∃ k, trip i j k = true ∨ trip k j i = true)
      (fun i j => adj i j = true)
      (fun i j k => i ≠ k ∧ adj i k = false ∧ trip i j k = false) x y) :
    checkForcedArrow adj trip x y = true := by
  apply (checkForcedArrowCorrect adj trip x y).2
  intro r compatible
  apply pcPropagationSound (rankArrow (fun i j => adj i j) r) _ _ _ _ derived
  · intro i path
    have increases {a b : V} (p : Relation.TransGen (rankArrow (fun i j => adj i j) r) a b) :
        r a < r b := by
      induction p with
      | single h => exact h.2
      | tail _ h ih => exact ih.trans h.2
    exact (lt_irrefl _) (increases path)
  · rintro i j ⟨k,h | h⟩
    · exact ((compatible.2 i j k).1 h).2.2.1
    · exact ((compatible.2 k j i).1 h).2.2.2
  · intro i j edge
    rcases lt_or_gt_of_ne (compatible.1 i j edge) with h | h
    · exact Or.inl ⟨edge,h⟩
    · exact Or.inr ⟨(symm j i).trans edge,h⟩
  · rintro i j k ⟨distinct,absent,unmarked⟩
    have missing : ¬ adj i k = true := by simp [absent]
    refine ⟨?_, ?_⟩
    · rintro (fwd | back)
      · exact missing fwd.1
      · exact missing ((symm i k).trans back.1)
    · intro incoming
      have present := (compatible.2 i j k).2 ⟨distinct,missing,incoming⟩
      simp [unmarked] at present


/-- Local collider conditions for placing s last in a topological order. -/
def sinkColliders {V : Type*} (adj : V → V → Prop) (trip : V → V → V → Prop) (s : V) :=
  (∀ i k, trip i s k ↔ i ≠ k ∧ ¬ adj i k ∧ adj i s ∧ adj k s) ∧
  (∀ j k, ¬ trip s j k) ∧ (∀ i j, ¬ trip i j s)

/-- A specified sink extends a compatible ordering of the remaining vertices
exactly when its local collider information permits every incident edge to
point into it. The construction preserves all comparisons off the sink. -/
theorem sinkExtensionCriterion {V : Type*} [Fintype V] (adj : V → V → Prop)
    (trip : V → V → V → Prop) (s : V) (loopless : ¬ adj s s) :
    (∃ r : V → ℕ, matchesColliders adj trip r ∧ ∀ i, i ≠ s → r i < r s) ↔
    sinkColliders adj trip s ∧
    ∃ q : {i : V // i ≠ s} → ℕ, matchesColliders
      (fun i j => adj i.val j.val) (fun i j k => trip i.val j.val k.val) q := by
  classical
  constructor
  · rintro ⟨r,hr,last⟩
    have into (i : V) : rankArrow adj r i s ↔ adj i s := by
      refine ⟨And.left, fun h => ⟨h,last i ?_⟩⟩
      rintro rfl
      exact loopless h
    have out (j : V) : ¬ rankArrow adj r s j := by
      by_cases h : j = s
      · subst j; exact fun e => e.2.false
      · exact fun e => (Nat.lt_asymm (last j h)) e.2
    refine ⟨⟨fun i k => by simpa only [into] using hr.2 i s k,
      fun j k h => out j ((hr.2 s j k).1 h).2.2.1,
      fun i j h => out j ((hr.2 i j s).1 h).2.2.2⟩,fun i => r i.val, ?_⟩
    refine ⟨fun i j => hr.1 i.val j.val, fun i j k => ?_⟩
    simpa only [rankArrow, Ne, Subtype.ext_iff] using hr.2 i.val j.val k.val
  · rintro ⟨localInfo,q,hq⟩
    obtain ⟨f,hf⟩ := compressDAGRanks q
    let n := Fintype.card {i : V // i ≠ s}
    let r (i : V) := if h : i = s then n else (f ⟨i,h⟩).val
    have last (i : V) (h : i ≠ s) : r i < r s := by
      simpa [r,h,n] using (f ⟨i,h⟩).isLt
    have cmp (i j : {v : V // v ≠ s}) : r i.val < r j.val ↔ q i < q j := by
      simpa [r,i.property,j.property] using hf i j
    have into (i : V) : rankArrow adj r i s ↔ adj i s := by
      refine ⟨And.left, fun h => ⟨h,last i ?_⟩⟩
      rintro rfl
      exact loopless h
    have out (j : V) : ¬ rankArrow adj r s j := by
      by_cases h : j = s
      · subst j; exact fun e => e.2.false
      · exact fun e => (Nat.lt_asymm (last j h)) e.2
    refine ⟨r,⟨?_,?_⟩,last⟩
    · intro i j edge
      by_cases hi : i = s
      · subst i
        by_cases hj : j = s
        · exact (loopless (hj ▸ edge)).elim
        · exact (last j hj).ne'
      by_cases hj : j = s
      · subst j; exact (last i hi).ne
      rcases lt_or_gt_of_ne (hq.1 ⟨i,hi⟩ ⟨j,hj⟩ edge) with h | h
      · exact ((cmp ⟨i,hi⟩ ⟨j,hj⟩).2 h).ne
      · exact ((cmp ⟨j,hj⟩ ⟨i,hi⟩).2 h).ne'
    · intro i j k
      by_cases hj : j = s
      · subst j; simpa only [into] using localInfo.1 i k
      by_cases hi : i = s
      · subst i; simp [localInfo.2.1 j k,out]
      by_cases hk : k = s
      · subst k; simp [localInfo.2.2 i j,out]
      have c := hq.2 ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
      simpa only [rankArrow, (cmp ⟨i,hi⟩ ⟨j,hj⟩).symm, (cmp ⟨k,hk⟩ ⟨j,hj⟩).symm,
        Ne, Subtype.ext_iff] using c

/-- In a realizable instance every locally eligible sink can be chosen.
Consequently peeling eligible sinks never requires backtracking. -/
theorem eligibleSinkCanBeLast {V : Type*} [Fintype V] (adj : V → V → Prop)
    (trip : V → V → V → Prop) (s : V) (loopless : ¬ adj s s)
    (eligible : sinkColliders adj trip s) (q : V → ℕ) (valid : matchesColliders adj trip q) :
    ∃ r : V → ℕ, matchesColliders adj trip r ∧ ∀ i, i ≠ s → r i < r s := by
  apply (sinkExtensionCriterion adj trip s loopless).2
  refine ⟨eligible,fun i => q i.val,fun i j => valid.1 i.val j.val,fun i j k => ?_⟩
  simpa only [rankArrow, Ne, Subtype.ext_iff] using valid.2 i.val j.val k.val


/-- A locally eligible sink can be placed last while respecting arbitrary
required precedences, provided none requires this vertex to precede another. -/
theorem orderedSinkCanBeLast {V : Type*} [Fintype V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (s : V) (eligible : sinkColliders G.Adj trip s)
    (before : V → V → Prop) (lastOK : ∀ v, ¬ before s v)
    (q : V → ℕ) (valid : matchesColliders G.Adj trip q)
    (order : ∀ i j, before i j → q i < q j) :
    ∃ r, matchesColliders G.Adj trip r ∧ (∀ i j, before i j → r i < r j) ∧
      ∀ i, i ≠ s → r i < r s := by
  classical
  let r (i : V) := if i = s then Finset.univ.sup q + 1 else q i
  have last (i : V) (h : i ≠ s) : r i < r s := by
    simpa [r,h] using Nat.lt_succ_of_le (Finset.le_sup (f := q) (Finset.mem_univ i))
  have into (i : V) : rankArrow G.Adj r i s ↔ G.Adj i s :=
    ⟨And.left,fun e => ⟨e,last i e.ne⟩⟩
  have out (j : V) : ¬ rankArrow G.Adj r s j := fun e => Nat.lt_asymm e.2 (last j e.1.ne.symm)
  refine ⟨r,⟨?_,?_⟩,?_,last⟩
  · intro i j edge
    by_cases hi : i = s
    · subst i
      exact (last j edge.ne.symm).ne'
    by_cases hj : j = s
    · subst j
      exact (last i hi).ne
    simpa [r,hi,hj] using valid.1 i j edge
  · intro i j k
    by_cases hj : j = s
    · subst j
      simpa only [into] using eligible.1 i k
    by_cases hi : i = s
    · subst i
      simp [eligible.2.1 j k,out]
    by_cases hk : k = s
    · subst k
      simp [eligible.2.2 i j,out]
    simpa [rankArrow,r,hi,hj,hk] using valid.2 i j k
  · intro i j h
    have hi : i ≠ s := fun e => lastOK j (e ▸ h)
    by_cases hj : j = s
    · subst j
      exact last i hi
    simpa [r,hi,hj] using order i j h

private def eligible {V : Type*} (vs : List V) [DecidableEq V]
    (adj : V → V → Bool) (trip : V → V → V → Bool) (s : V) : Bool :=
  vs.all fun i => vs.all fun k =>
    (trip i s k == (i != k && !(adj i k) && adj i s && adj k s)) &&
    !(trip s i k) && !(trip i k s)

private theorem eligible_iff {V : Type*} [DecidableEq V] (vs : List V)
    (all : ∀ v, v ∈ vs) (adj : V → V → Bool) (trip : V → V → V → Bool) (s : V) :
    eligible vs adj trip s = true ↔ sinkColliders (fun i j => adj i j) (fun i j k => trip i j k) s := by
  simp only [eligible,List.all_eq_true,all, true_implies,Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true',sinkColliders]
  constructor
  · intro h
    refine ⟨?_,fun j k => by simpa using (h j k).1.2,fun i j => by simpa using (h i j).2⟩
    intro i k
    rw [(h i k).1.1]
    simp [and_assoc]
  · rintro ⟨center,left,right⟩ i k
    refine ⟨⟨?_,by simpa using left i k⟩,by simpa using right i k⟩
    apply Bool.eq_iff_iff.mpr
    simpa [and_assoc] using center i k

private def withoutSink {V : Type*} [DecidableEq V] (vs : List V) (s : V) :
    List {v : V // v ≠ s} :=
  vs.filterMap (fun v => if h : v ≠ s then some ⟨v,h⟩ else none)

/-- Remove the first eligible sink in the supplied vertex order. -/
def peelCompatible : (fuel : ℕ) → {V : Type} → [DecidableEq V] →
    List V → (V → V → Bool) → (V → V → V → Bool) → Bool
  | 0, _, _, vs, _, _ => vs.isEmpty
  | n+1, _, _, vs, adj, trip =>
    match vs.find? (eligible vs adj trip) with
    | none => vs.isEmpty
    | some s => peelCompatible n (withoutSink vs s)
        (fun u v => adj u.val v.val) (fun u v w => trip u.val v.val w.val)

private theorem maxEligible {V : Type} [Fintype V] [Nonempty V]
    (adj : V → V → Bool) (trip : V → V → V → Bool) (r : V → ℕ)
    (valid : matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) r) :
    ∃ s, sinkColliders (fun i j => adj i j) (fun i j k => trip i j k) s := by
  obtain ⟨s,_,h⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have top (v : V) := h v (Finset.mem_univ v)
  have into (v : V) : rankArrow (fun i j => adj i j) r v s ↔ adj v s = true :=
    ⟨And.left, fun e => ⟨e,lt_of_le_of_ne (top v) (valid.1 v s e)⟩⟩
  have out (v : V) : ¬ rankArrow (fun i j => adj i j) r s v := fun e => (Nat.not_lt_of_ge (top v)) e.2
  exact ⟨s,fun i k => by simpa only [into] using valid.2 i s k,
    fun j k h => out j ((valid.2 s j k).1 h).2.2.1,
    fun i j h => out j ((valid.2 i j s).1 h).2.2.2⟩

/-- With sufficient fuel and a complete vertex list, sink elimination accepts
exactly the skeletons and collider specifications with a compatible ranking. -/
theorem peelCompatibleCorrect (fuel : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (vs : List V) (all : ∀ v, v ∈ vs) (adj : V → V → Bool) (trip : V → V → V → Bool)
    (loops : ∀ i, adj i i = false) (enough : Fintype.card V ≤ fuel) :
    peelCompatible fuel vs adj trip = true ↔
      ∃ r, matchesColliders (fun i j => adj i j) (fun i j k => trip i j k) r := by
  induction fuel generalizing V with
  | zero =>
    have empty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    cases vs with
    | nil => exact ⟨fun _ => ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i⟩,fun _ => rfl⟩
    | cons i _ => exact isEmptyElim i
  | succ n ih =>
    cases found : vs.find? (eligible vs adj trip) with
    | none =>
      simp only [peelCompatible,found]
      constructor
      · intro h
        have nil := List.isEmpty_iff.mp h
        have empty : IsEmpty V := ⟨fun v => by simpa [nil] using all v⟩
        exact ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
      · rintro ⟨r,hr⟩
        cases vs with
        | nil => rfl
        | cons i rest =>
          haveI : Nonempty V := ⟨i⟩
          obtain ⟨s,hs⟩ := maxEligible adj trip r hr
          exact False.elim ((List.find?_eq_none.mp found) s (all s)
            ((eligible_iff _ all adj trip s).2 hs))
    | some s =>
      have elig := (eligible_iff _ all adj trip s).1 (List.find?_some found)
      have suball (v : {i : V // i ≠ s}) : v ∈ withoutSink vs s :=
        List.mem_filterMap.mpr ⟨v.val,all _,by simp [v.property]⟩
      have decrease := Fintype.card_subtype_lt (p := fun i => i ≠ s) (x := s) (by simp)
      simp only [peelCompatible,found]
      rw [ih _ suball _ _ (fun i => loops i.val) (Nat.le_of_lt_succ (lt_of_lt_of_le decrease enough))]
      constructor
      · intro sub
        obtain ⟨r,hr,_⟩ := (sinkExtensionCriterion _ _ s (by simp [loops])).2 ⟨elig,sub⟩
        exact ⟨r,hr⟩
      · rintro ⟨r,hr⟩
        exact ((sinkExtensionCriterion _ _ s (by simp [loops])).1
          (eligibleSinkCanBeLast _ _ s (by simp [loops]) elig r hr)).2

private def canRoot {V : Type*} (G : SimpleGraph V) (s : V) :=
  ∃ r : V → ℕ, matchesColliders G.Adj (fun _ _ _ => False) r ∧
    ∀ v, G.Adj s v → r s < r v

/-- Move a source across one edge of a triangle-free collider-free skeleton. -/

private theorem reverseCompatible {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (r : V → ℕ) (valid : matchesColliders G.Adj trip r)
    (a b : V) (ab : rankArrow G.Adj r a b)
    (cov : ∀ u, u ≠ a → (rankArrow G.Adj r u b ↔ rankArrow G.Adj r u a)) :
    ∃ q, matchesColliders G.Adj trip q ∧ ∀ u v, rankArrow G.Adj q u v ↔
      (rankArrow G.Adj r u v ∧ ¬ (u = a ∧ v = b)) ∨ (u = b ∧ v = a) := by
  let edge := rankArrow G.Adj r
  obtain ⟨⟨q,ord⟩,skeleton,colliders⟩ := coveredReversalGraph edge r (fun _ _ e => e.2) a b ab cov
  let rev := fun u v => (edge u v ∧ ¬ (u = a ∧ v = b)) ∨ (u = b ∧ v = a)
  have oldAdj (u v : V) : (edge u v ∨ edge v u) ↔ G.Adj u v := by
    constructor
    · rintro (h|h); exact h.1; exact h.1.symm
    · intro h
      rcases lt_or_gt_of_ne (valid.1 u v h) with lt | gt
      exact Or.inl ⟨h,lt⟩
      exact Or.inr ⟨h.symm,gt⟩
  have newAdj (u v : V) : (rev u v ∨ rev v u) ↔ G.Adj u v := (skeleton u v).trans (oldAdj u v)
  have orient (u v : V) : rankArrow G.Adj q u v ↔ rev u v := by
    constructor
    · intro h
      exact ((newAdj u v).2 h.1).resolve_right (fun back => Nat.lt_asymm h.2 (ord v u back))
    · intro h
      exact ⟨(newAdj u v).1 (.inl h),ord u v h⟩
  refine ⟨q,⟨?_,?_⟩,orient⟩
  · intro u v h
    rcases (newAdj u v).2 h with e|e
    exact (ord u v e).ne
    exact (ord v u e).ne'
  · intro u v w
    rw [valid.2,orient,orient]
    have col := colliders u v w
    change (u ≠ w ∧ rev u v ∧ rev w v ∧ ¬ (rev u w ∨ rev w u)) ↔
      (u ≠ w ∧ edge u v ∧ edge w v ∧ ¬ (edge u w ∨ edge w u)) at col
    rw [newAdj,oldAdj] at col
    change (_ ∧ _ ∧ edge u v ∧ edge w v) ↔ _
    tauto

private theorem moveCompatibleRoot {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (triangle : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (trip : V → V → V → Prop) {a b : V} (ab : G.Adj a b)
    (clear : ∀ u w, ¬ trip u b w)
    (root : ∃ r, matchesColliders G.Adj trip r ∧ ∀ v, G.Adj a v → r a < r v) :
    ∃ q, matchesColliders G.Adj trip q ∧ ∀ v, G.Adj b v → q b < q v := by
  obtain ⟨r,valid,src⟩ := root
  let edge := rankArrow G.Adj r
  have eab : edge a b := ⟨ab,src b ab⟩
  have noParent (v : V) : ¬ edge v a := fun e => Nat.lt_asymm (src v e.1.symm) e.2
  have noOther (v : V) (ne : v ≠ a) : ¬ edge v b := by
    intro e
    exact clear v a ((valid.2 v b a).2 ⟨ne,triangle e.1 ab.symm,e,eab⟩)
  have cov (v : V) (ne : v ≠ a) : edge v b ↔ edge v a :=
    ⟨fun e => (noOther v ne e).elim,fun e => (noParent v e).elim⟩
  obtain ⟨q,hq,flip⟩ := reverseCompatible G _ r valid a b eab cov
  refine ⟨q,hq,?_⟩
  intro v h
  rcases lt_or_gt_of_ne (hq.1 b v h) with lt | gt
  · exact lt
  · have back := (flip v b).1 ⟨h.symm,gt⟩
    rcases back with ⟨e,keep⟩ | ⟨_,eq⟩
    · by_cases va : v = a
      · exact (keep ⟨va,rfl⟩).elim
      · exact (noOther v va e).elim
    · exact (ab.ne eq.symm).elim

/-- On a triangle-free skeleton a compatible source may move along any
path that never enters a recorded collider center. Colliders elsewhere
remain fixed in every resulting orientation. -/
theorem reachableCompatibleSource {V : Type*} (G : SimpleGraph V)
    (trip : V → V → V → Prop)
    (triangle : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    {s x : V} (r : V → ℕ) (valid : matchesColliders G.Adj trip r)
    (source : ∀ v, G.Adj s v → r s < r v)
    (path : Relation.ReflTransGen (fun a b => G.Adj a b ∧ ∀ u w, ¬ trip u b w) s x) :
    ∃ q, matchesColliders G.Adj trip q ∧ ∀ v, G.Adj x v → q x < q v := by
  classical
  induction path with
  | refl => exact ⟨r,valid,source⟩
  | tail _ step ih => exact moveCompatibleRoot G triangle trip step.1 step.2 ih

/-- On a triangle-free skeleton every oriented edge either follows from
collider seeds and R1 or admits a compatible orientation rooted at its head. -/
theorem triangleFreeOrientationAlternative {V : Type*} (G : SimpleGraph V)
    (trip : V → V → V → Prop)
    (triangle : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (r : V → ℕ) (valid : matchesColliders G.Adj trip r) (x y : V)
    (xy : rankArrow G.Adj r x y) :
    PCOrientation (fun a b => ∃ c, trip a b c ∨ trip c b a) G.Adj
      (fun a b c => a ≠ c ∧ ¬ G.Adj a c ∧ ¬ trip a b c) x y ∨
      ∃ q, matchesColliders G.Adj trip q ∧ ∀ v, G.Adj y v → q y < q v := by
  classical
  by_cases other : ∃ z, z ≠ x ∧ rankArrow G.Adj r z y
  · obtain ⟨z,ne,zy⟩ := other
    exact Or.inl (.seed ⟨z,Or.inl ((valid.2 x y z).2
      ⟨ne.symm,triangle xy.1 zy.1.symm,xy,zy⟩)⟩)
  have clear (u w : V) (t : trip u y w) : False := by
    obtain ⟨ne,_,uy,wy⟩ := (valid.2 u y w).1 t
    by_cases h : u = x
    · exact other ⟨w,h ▸ ne.symm,wy⟩
    · exact other ⟨u,h,uy⟩
  by_cases parent : ∃ p, rankArrow G.Adj r p x
  · obtain ⟨p,px⟩ := parent
    rcases triangleFreeOrientationAlternative G trip triangle r valid p x px with prior | root
    · have ne : p ≠ y := fun e => (px.2.trans xy.2).ne (congrArg r e)
      have nc : ¬ trip p x y := fun t =>
        Nat.lt_asymm xy.2 ((valid.2 p x y).1 t).2.2.2.2
      exact Or.inl (.r1 prior xy.1 ⟨ne,triangle px.1 xy.1,nc⟩)
    · exact Or.inr (moveCompatibleRoot G triangle trip xy.1 clear root)
  · apply Or.inr (moveCompatibleRoot G triangle trip xy.1 clear _)
    refine ⟨r,valid,?_⟩
    intro v xv
    exact lt_of_not_ge fun le => parent ⟨v,xv.symm,
      lt_of_le_of_ne le (valid.1 x v xv).symm⟩
termination_by r x
decreasing_by exact px.2

/-- Completeness of collider seeding and propagation for forced arrows on
a realizable triangle-free skeleton. -/
theorem triangleFreeForcedArrowDerived {V : Type*} (G : SimpleGraph V)
    (trip : V → V → V → Prop)
    (triangle : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (r : V → ℕ) (valid : matchesColliders G.Adj trip r) (x y : V)
    (forced : ∀ q, matchesColliders G.Adj trip q → rankArrow G.Adj q x y) :
    PCOrientation (fun a b => ∃ c, trip a b c ∨ trip c b a) G.Adj
      (fun a b c => a ≠ c ∧ ¬ G.Adj a c ∧ ¬ trip a b c) x y := by
  rcases triangleFreeOrientationAlternative G trip triangle r valid x y
    (forced r valid) with derived | ⟨q,hq,root⟩
  · exact derived
  · have xy := forced q hq
    exact (Nat.lt_asymm xy.2 (root x xy.1.symm)).elim

/-- With a connected triangle-free skeleton and a realizable empty collider
list, every vertex can be a source. Thus for each edge both directions occur
among the compatible DAGs. -/
theorem colliderFreeRoots {V : Type*} [Fintype V] (G : SimpleGraph V)
    (connected : G.Connected)
    (triangle : ∀ {u v w}, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (r : V → ℕ) (valid : matchesColliders G.Adj (fun _ _ _ => False) r)
    (x : V) : ∃ q, matchesColliders G.Adj (fun _ _ _ => False) q ∧
      ∀ y, G.Adj x y → q x < q y := by
  classical
  haveI : Nonempty V := ⟨x⟩
  obtain ⟨s,_,minimum⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have start : canRoot G s := ⟨r,valid,fun v h =>
    lt_of_le_of_ne (minimum v (Finset.mem_univ v)) (valid.1 s v h)⟩
  have path := (G.reachable_iff_reflTransGen s x).1 (connected s x)
  change canRoot G x
  induction path with
  | refl => exact start
  | tail _ step ih => exact moveCompatibleRoot G triangle _ step (by simp) ih


/-- In a compatible ranked DAG, consider a vertex eligible to be a sink.
If it still has children, its earliest child is joined to it by a covered
edge. Reversing this edge moves one incident arrow into the sink. -/
theorem eligibleSinkCoveredChild {V : Type*} [Fintype V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (r : V → ℕ) (valid : matchesColliders G.Adj trip r)
    (s : V) (eligible : sinkColliders G.Adj trip s)
    (child : ∃ c, rankArrow G.Adj r s c) :
    ∃ c, rankArrow G.Adj r s c ∧ (∀ v, rankArrow G.Adj r s v → r c ≤ r v) ∧
      ∀ u, u ≠ s → (rankArrow G.Adj r u c ↔ rankArrow G.Adj r u s) := by
  classical
  let children := Finset.univ.filter (rankArrow G.Adj r s)
  obtain ⟨v,hv⟩ := child
  have nonempty : children.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨c,hc,minimal⟩ := Finset.exists_min_image children r nonempty
  have sc := (Finset.mem_filter.mp hc).2
  change rankArrow G.Adj r s c at sc
  refine ⟨c,sc,fun v e => minimal v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩),?_⟩
  intro u us
  constructor
  · intro uc
    have adj : G.Adj u s := by
      by_contra missing
      exact eligible.2.2 u c ((valid.2 u c s).2 ⟨us,missing,uc,sc⟩)
    refine ⟨adj,?_⟩
    rcases lt_or_gt_of_ne (valid.1 u s adj) with before | later
    · exact before
    · have mem : u ∈ children := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj.symm,later⟩
      exact (Nat.not_lt_of_ge (minimal u mem) uc.2).elim
  · intro parent
    have before := parent.2.trans sc.2
    refine ⟨?_,before⟩
    by_contra missing
    have uc : u ≠ c := fun e => (Nat.ne_of_lt before) (congrArg r e)
    have forced := (eligible.1 u c).2 ⟨uc,missing,parent.1,sc.1.symm⟩
    exact Nat.lt_asymm sc.2 ((valid.2 u s c).1 forced).2.2.2.2

/-- A sequence of covered reversals out of s, indexed by its length.
Each intermediate ordering realizes the same skeleton and colliders. -/
inductive SinkReversals {V : Type*} (G : SimpleGraph V) (trip : V → V → V → Prop) (s : V) :
    (V → ℕ) → ℕ → (V → ℕ) → Prop where
  | stop (r) : SinkReversals G trip s r 0 r
  | step {r q z n} (c : V) (child : rankArrow G.Adj r s c)
      (covered : ∀ v, v ≠ s → (rankArrow G.Adj r v c ↔ rankArrow G.Adj r v s))
      (valid : matchesColliders G.Adj trip q)
      (flip : ∀ u v, rankArrow G.Adj q u v ↔
        (rankArrow G.Adj r u v ∧ ¬ (u = s ∧ v = c)) ∨ (u = c ∧ v = s))
      (rest : SinkReversals G trip s q n z) : SinkReversals G trip s r (n+1) z

theorem eligibleSinkReversalSequence {V : Type*} [Fintype V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (s : V) (eligible : sinkColliders G.Adj trip s)
    (r : V → ℕ) (valid : matchesColliders G.Adj trip r) :
    ∃ z, SinkReversals G trip s r (Nat.card {v // rankArrow G.Adj r s v}) z ∧
      matchesColliders G.Adj trip z ∧ ∀ v, ¬ rankArrow G.Adj z s v := by
  classical
  let children (q : V → ℕ) := Finset.univ.filter (rankArrow G.Adj q s)
  suffices aux : ∀ n q, matchesColliders G.Adj trip q → (children q).card = n →
      ∃ z, SinkReversals G trip s q n z ∧ matchesColliders G.Adj trip z ∧
        ∀ v, ¬ rankArrow G.Adj z s v by
    apply aux _ r valid
    simp [children,Nat.card_eq_fintype_card,Fintype.card_subtype]
  intro n
  induction n with
  | zero =>
    intro q hq count
    refine ⟨q,.stop _,hq,?_⟩
    intro v hv
    have mem : v ∈ children q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    simp [Finset.card_eq_zero.mp count] at mem
  | succ n ih =>
    intro q hq count
    have pos : 0 < (children q).card := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
    obtain ⟨c,sc,_,covered⟩ := eligibleSinkCoveredChild G trip q hq s eligible
      ⟨v,(Finset.mem_filter.mp hv).2⟩
    obtain ⟨q',hq',flip⟩ := reverseCompatible G trip q hq s c sc covered
    have erased : children q' = (children q).erase c := by
      ext u
      simp only [children,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,flip]
      have ne := sc.1.ne
      tauto
    have mem : c ∈ children q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sc⟩
    obtain ⟨z,path,hz,sink⟩ := ih q' hq' (by rw [erased,Finset.card_erase_of_mem mem,count]; omega)
    exact ⟨z,.step c sc covered hq' flip path,hz,sink⟩

/-- Two compatible DAGs that disagree admit a covered reversal correcting
one disagreement. Choose the latest source in the target ordering, then
its earliest disagreeing child in the current ordering. -/
theorem disagreeingCoveredEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (r t : V → ℕ)
    (hr : matchesColliders G.Adj trip r) (ht : matchesColliders G.Adj trip t)
    (different : ∃ a b, rankArrow G.Adj r a b ∧ rankArrow G.Adj t b a) :
    ∃ a b, rankArrow G.Adj r a b ∧ rankArrow G.Adj t b a ∧
      ∀ u, u ≠ a → (rankArrow G.Adj r u b ↔ rankArrow G.Adj r u a) := by
  classical
  let wrong (a b : V) := rankArrow G.Adj r a b ∧ rankArrow G.Adj t b a
  let sources := Finset.univ.filter (fun a => ∃ b, wrong a b)
  obtain ⟨x,y,hxy⟩ := different
  obtain ⟨a,ha,latest⟩ := Finset.exists_max_image sources t
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hxy⟩⟩
  let children := Finset.univ.filter (wrong a)
  obtain ⟨z,hz⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨b,hb,earliest⟩ := Finset.exists_min_image children r
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  have ab : wrong a b := (Finset.mem_filter.mp hb).2
  have maxSource (u v : V) (h : wrong u v) : t u ≤ t a :=
    latest u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,h⟩)
  have minChild (u : V) (h : wrong a u) : r b ≤ r u :=
    earliest u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨a,b,ab.1,ab.2,?_⟩
  intro u ua
  constructor
  · intro ub
    have near : G.Adj u a := by
      by_contra missing
      have collider := (hr.2 u b a).2 ⟨ua,missing,ub,ab.1⟩
      exact Nat.lt_asymm ab.2.2 ((ht.2 u b a).1 collider).2.2.2.2
    rcases lt_or_gt_of_ne (hr.1 u a near) with h | h
    · exact ⟨near,h⟩
    · rcases lt_or_gt_of_ne (ht.1 u a near) with before | after
      · exact (Nat.not_lt_of_ge (minChild u ⟨⟨near.symm,h⟩,near,before⟩) ub.2).elim
      · have other : wrong u b := ⟨ub,ub.1.symm,ab.2.2.trans after⟩
        exact (Nat.not_lt_of_ge (maxSource u b other) after).elim
  · intro parent
    have before := parent.2.trans ab.1.2
    refine ⟨?_,before⟩
    by_contra missing
    have ut : t u < t a := by
      rcases lt_or_gt_of_ne (ht.1 u a parent.1) with h|h
      · exact h
      · exact (Nat.not_lt_of_ge (maxSource u a ⟨parent,parent.1.symm,h⟩) h).elim
    have ne : u ≠ b := fun eq => (Nat.ne_of_lt before) (congrArg r eq)
    have collider := (ht.2 u a b).2 ⟨ne,missing,⟨parent.1,ut⟩,ab.2⟩
    exact Nat.lt_asymm ab.1.2 ((hr.2 u a b).1 collider).2.2.2.2

/-- A covered reversal toward the target, with all other directions fixed. -/
def correctsArrow {V : Type*} (G : SimpleGraph V) (trip : V → V → V → Prop)
    (target r q : V → ℕ) := matchesColliders G.Adj trip q ∧
    ∃ a b, rankArrow G.Adj r a b ∧ rankArrow G.Adj target b a ∧
      (∀ u, u ≠ a → (rankArrow G.Adj r u b ↔ rankArrow G.Adj r u a)) ∧
      ∀ u v, rankArrow G.Adj q u v ↔
        (rankArrow G.Adj r u v ∧ ¬ (u = a ∧ v = b)) ∨ (u = b ∧ v = a)

/-- Transform any compatible DAG into any other by covered reversals.
Every step corrects a target disagreement, so no edge is reversed twice. -/
theorem compatibleDAGTransformation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (r t : V → ℕ)
    (hr : matchesColliders G.Adj trip r) (ht : matchesColliders G.Adj trip t) :
    ∃ z, Relation.ReflTransGen (correctsArrow G trip t) r z ∧
      ∀ i j, rankArrow G.Adj z i j ↔ rankArrow G.Adj t i j := by
  classical
  let differences (q : V → ℕ) := (Finset.univ : Finset (V × V)).filter
    (fun e => rankArrow G.Adj q e.1 e.2 ∧ rankArrow G.Adj t e.2 e.1)
  suffices aux : ∀ n q, matchesColliders G.Adj trip q → (differences q).card = n →
      ∃ z, Relation.ReflTransGen (correctsArrow G trip t) q z ∧
        ∀ i j, rankArrow G.Adj z i j ↔ rankArrow G.Adj t i j from aux _ r hr rfl
  intro n
  induction n with
  | zero =>
    intro q hq empty
    have agree {i j : V} (f : rankArrow G.Adj q i j) (b : rankArrow G.Adj t j i) : False := by
      have mem : (i,j) ∈ differences q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,b⟩
      simp [Finset.card_eq_zero.mp empty] at mem
    refine ⟨q,.refl,fun i j => ⟨?_,?_⟩⟩
    · intro f
      rcases lt_or_gt_of_ne (ht.1 i j f.1) with h|h
      exact ⟨f.1,h⟩
      exact (agree f ⟨f.1.symm,h⟩).elim
    · intro f
      rcases lt_or_gt_of_ne (hq.1 i j f.1) with h|h
      exact ⟨f.1,h⟩
      exact (agree ⟨f.1.symm,h⟩ f).elim
  | succ n ih =>
    intro q hq count
    obtain ⟨⟨i,j⟩,mem⟩ := Finset.card_pos.mp (show 0 < (differences q).card by omega)
    obtain ⟨a,b,ab,ba,cov⟩ := disagreeingCoveredEdge G trip q t hq ht
      ⟨i,j,(Finset.mem_filter.mp mem).2⟩
    obtain ⟨next,valid,flip⟩ := reverseCompatible G trip q hq a b ab cov
    have erase : differences next = (differences q).erase (a,b) := by
      ext ⟨u,v⟩
      simp only [differences,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,flip,
        Prod.mk.injEq]
      have impossible : ¬ rankArrow G.Adj t a b := fun h => Nat.lt_asymm ba.2 h.2
      grind
    have corrected : (a,b) ∈ differences q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,ba⟩
    obtain ⟨z,path,done⟩ := ih next valid (by rw [erase,Finset.card_erase_of_mem corrected,count]; omega)
    exact ⟨z,(Relation.ReflTransGen.single (show correctsArrow G trip t q next from
      ⟨valid,a,b,ab,ba,cov,flip⟩)).trans path,done⟩

/-- Scores computed by summing increments of a common set function
over nodes and their parents. Gaussian log determinants give one such
function, and a linear cost per parent is allowed separately. -/
noncomputable def incrementScore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : V → ℕ) (H : Finset V → ℝ) (cost : ℝ) : ℝ := by
  classical
  exact ∑ v, let P := Finset.univ.filter (fun u => rankArrow G.Adj r u v)
             H (insert v P) - H P - cost * P.card

theorem equivalentIncrementScore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (trip : V → V → V → Prop) (r t : V → ℕ) (hr : matchesColliders G.Adj trip r)
    (ht : matchesColliders G.Adj trip t) (H : Finset V → ℝ) (cost : ℝ) :
    incrementScore G r H cost = incrementScore G t H cost := by
  classical
  let parents (q : V → ℕ) (v : V) := Finset.univ.filter (fun u => rankArrow G.Adj q u v)
  let term (v : V) (P : Finset V) := H (insert v P) - H P - cost * P.card
  obtain ⟨z,path,same⟩ := compatibleDAGTransformation G trip r t hr ht
  have stable {q k : V → ℕ} (step : correctsArrow G trip t q k) :
      incrementScore G q H cost = incrementScore G k H cost := by
    obtain ⟨_,a,b,ab,_,cov,flip⟩ := step
    have ne := ab.1.ne
    have self (q : V → ℕ) (v : V) : ¬ rankArrow G.Adj q v v := fun e => e.2.false
    have back : ¬ rankArrow G.Adj q b a := fun e => Nat.lt_asymm ab.2 e.2
    have pa : a ∉ parents q a := by simp [parents,self]
    have pb : b ∉ parents q a := by simp [parents,back]
    have orig : parents q b = insert a (parents q a) := by
      ext u
      simp only [parents,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      by_cases h : u = a
      · subst u; simp [ab]
      · simp [h,cov u h]
    have endA : parents k a = insert b (parents q a) := by
      ext u
      simp [parents,flip,ne,ne.symm,or_comm]
    have endB : parents k b = parents q a := by
      ext u
      simp only [parents,Finset.mem_filter,Finset.mem_univ,true_and,flip]
      by_cases h : u = a
      · subst u; simp [ne,ne.symm,self]
      · simp [h,ne,ne.symm,cov u h]
    have other (v : V) (va : v ≠ a) (vb : v ≠ b) : parents k v = parents q v := by
      ext u
      simp [parents,flip,va,vb]
    let rest := (Finset.univ.erase a).erase b
    have split (f : V → ℝ) : ∑ v, f v = ∑ v ∈ rest, f v + f b + f a := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
      rw [← Finset.sum_erase_add _ _ (show b ∈ Finset.univ.erase a by simp [ne.symm])]
    change (∑ v, term v (parents q v)) = ∑ v, term v (parents k v)
    rw [split,split (fun v => term v (parents k v)),endA,endB,orig]
    have shared : (∑ v ∈ rest, term v (parents k v)) = ∑ v ∈ rest, term v (parents q v) := by
      apply Finset.sum_congr rfl
      intro v hv
      rcases Finset.mem_erase.mp hv with ⟨vb,h⟩
      rw [other v (Finset.mem_erase.mp h).1 vb]
    rw [shared]
    simp only [term, Finset.card_insert_of_not_mem pa, Finset.card_insert_of_not_mem pb,
      Finset.insert_comm b a]
    ring
  have chain : incrementScore G r H cost = incrementScore G z H cost := by
    clear same
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans (stable step)
  apply chain.trans
  apply Finset.sum_congr rfl
  intro v _
  have p : parents z v = parents t v := by ext u; simp [parents,same]
  exact congrArg (term v) p
open Filter Topology

private theorem bicCutoffBounds (a : ℝ) (ha : 0 < a) :
    1/(1+a) ≤ (1-Real.exp (-a))/a ∧ (1-Real.exp (-a))/a ≤ 1 := by
  have h := Real.add_one_le_exp a
  have h' := Real.add_one_le_exp (-a)
  rw [Real.exp_neg]
  constructor
  · apply (le_div_iff₀ ha).2
    field_simp [show 0 < 1+a by linarith, Real.exp_pos a]
    apply (div_le_div_iff₀ (by linarith) (Real.exp_pos a)).2
    nlinarith
  · rw [Real.exp_neg] at h'
    apply (div_le_iff₀ ha).2
    linarith

/-- The exact squared partial-correlation cutoff for one BIC parameter is
asymptotic to log(n)/n. -/
theorem bicCutoffLimit :
    Tendsto (fun n : ℕ => (1-Real.exp (-(Real.log n/(n:ℝ))))/(Real.log n/(n:ℝ)))
      atTop (𝓝 1) := by
  let a := fun n : ℕ => Real.log n/(n:ℝ)
  have small : Tendsto a atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lower : Tendsto (fun n => 1/(1+a n)) atTop (𝓝 1) := by
    simpa [Pi.div_def,Pi.add_def] using (tendsto_const_nhds (x := (1:ℝ))).div
      (tendsto_const_nhds.add small) (by norm_num : (1:ℝ)+0 ≠ 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  all_goals
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h : (1:ℝ) < n := by exact_mod_cast hn
    have pos : 0 < a n := div_pos (Real.log_pos h) (by linarith)
  · exact (bicCutoffBounds _ pos).1
  · exact (bicCutoffBounds _ pos).2

/-- On sequences whose squared partial correlation divided by log(n)/n
converges away from one, BIC's eventual decision is determined by the
side of one on which that limit falls. -/
theorem bicLocalDecision (r : ℕ → ℝ) (L : ℝ) (different : L ≠ 1)
    (rate : Tendsto (fun n : ℕ => (r n)^2 / (Real.log n/(n:ℝ))) atTop (𝓝 L)) :
    ∀ᶠ n : ℕ in atTop, (1-Real.exp (-(Real.log n/(n:ℝ))) < (r n)^2 ↔ 1 < L) := by
  rcases lt_or_gt_of_ne different with low | high
  · filter_upwards [rate.eventually_lt bicCutoffLimit low,eventually_gt_atTop 1] with n h hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have pos := div_pos (Real.log_pos hn') (show (0:ℝ) < n by linarith)
    have cmp := (div_lt_div_iff_of_pos_right pos).1 h
    simp [not_lt_of_ge cmp.le,not_lt_of_ge low.le]
  · filter_upwards [bicCutoffLimit.eventually_lt rate high,eventually_gt_atTop 1] with n h hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have pos := div_pos (Real.log_pos hn') (show (0:ℝ) < n by linarith)
    exact iff_of_true ((div_lt_div_iff_of_pos_right pos).1 h) high
/-- A fixed nonzero limiting partial correlation eventually exceeds the
one-parent BIC cutoff. -/
theorem bicFixedSignal (r : ℕ → ℝ) (rho : ℝ) (signal : rho ≠ 0)
    (consistent : Tendsto r atTop (𝓝 rho)) :
    ∀ᶠ n : ℕ in atTop, 1-Real.exp (-(Real.log n/(n:ℝ))) < (r n)^2 := by
  have small : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have cutoff : Tendsto (fun n : ℕ => 1-Real.exp (-(Real.log n/(n:ℝ)))) atTop (𝓝 0) := by
    simpa [Pi.sub_def] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (Real.continuous_exp.continuousAt.tendsto.comp small.neg)
  exact cutoff.eventually_lt (consistent.pow 2) (sq_pos_of_ne_zero signal)


private theorem secondMomentTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (integrable : Integrable (fun w => (f w)^2) μ)
    (a : ℝ) (pos : 0 < a) (event : Set Ω) (sub : ∀ w ∈ event, a ≤ (f w)^2) :
    μ.real event ≤ (∫ w, (f w)^2 ∂μ)/a := by
  apply (le_div_iff₀ pos).2
  calc
    _ ≤ μ.real {w | a ≤ (f w)^2} * a :=
      mul_le_mul_of_nonneg_right (measureReal_mono sub) pos.le
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun w => sq_nonneg (f w)) integrable a

/-- Under a zero partial correlation, an O(1/n) second moment suffices
for the probability of a spurious Gaussian BIC parent addition to vanish. -/
theorem bicFalseAddition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → Ω → ℝ) (C : ℝ) (integrable : ∀ n, Integrable (fun w => (r n w)^2) μ)
    (bound : ∀ᶠ n : ℕ in atTop, (n:ℝ)*(∫ w, (r n w)^2 ∂μ) ≤ C) :
    Tendsto (fun n : ℕ => μ.real {w | 1-Real.exp (-(Real.log n/(n:ℝ))) < (r n w)^2})
      atTop (𝓝 0) := by
  have grows := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ => (2*C)/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [bound,eventually_gt_atTop 1,bicCutoffLimit.eventually_const_lt
        (by norm_num : (1/2:ℝ) < 1)] with n moment hn cutoff
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have logpos := Real.log_pos hn'
    have npos : (0:ℝ) < n := by linarith
    let a := Real.log n/(n:ℝ)
    have apos : 0 < a := div_pos logpos npos
    have half := (lt_div_iff₀ apos).1 cutoff
    have h := secondMomentTail μ (r n) (integrable n) ((1/2)*a) (by positivity)
      {w | 1-Real.exp (-a) < (r n w)^2} (fun w hw => half.le.trans (le_of_lt hw))
    apply h.trans
    apply (div_le_div_iff₀ (by positivity) logpos).2
    dsimp [a]
    field_simp
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right moment logpos.le]

/-- For a fixed nonzero partial correlation, mean-square consistency
suffices for the probability of missing the candidate parent to vanish. -/
theorem bicMissedAddition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → Ω → ℝ) (rho : ℝ) (signal : rho ≠ 0)
    (integrable : ∀ n, Integrable (fun w => (r n w-rho)^2) μ)
    (mse : Tendsto (fun n => ∫ w, (r n w-rho)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ.real {w | (r n w)^2 ≤ 1-Real.exp (-(Real.log n/(n:ℝ)))})
      atTop (𝓝 0) := by
  let a := rho^2/4
  have pos : 0 < a := by dsimp [a]; positivity
  have upper : Tendsto (fun n => (∫ w, (r n w-rho)^2 ∂μ)/a) atTop (𝓝 0) := by
    simpa using mse.div_const a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · have half := bicFixedSignal (fun _ => rho/2) (rho/2) (by positivity) tendsto_const_nhds
    filter_upwards [half] with n small
    apply secondMomentTail μ (fun w => r n w-rho) (integrable n) a pos
    intro w missed
    change (r n w)^2 ≤ _ at missed
    dsimp [a]
    nlinarith [sq_nonneg (2*r n w-rho)]

/-- On a fixed finite family, local selection consistency holds uniformly.
The event covers every wrong sign, including any one queried adaptively. -/
theorem bicSimultaneousDecisions {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Q → ℕ → Ω → ℝ) (rho C : Q → ℝ)
    (integrable : ∀ q n, Integrable (fun w => (r q n w-rho q)^2) μ)
    (nullBound : ∀ q, rho q = 0 → ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(∫ w, (r q n w)^2 ∂μ) ≤ C q)
    (signalMSE : ∀ q, rho q ≠ 0 →
      Tendsto (fun n => ∫ w, (r q n w-rho q)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ.real {w | ∃ q, ¬
      ((1-Real.exp (-(Real.log n/(n:ℝ))) < (r q n w)^2) ↔ rho q ≠ 0)})
      atTop (𝓝 0) := by
  classical
  let err (q : Q) (n : ℕ) := {w | ¬
    ((1-Real.exp (-(Real.log n/(n:ℝ))) < (r q n w)^2) ↔ rho q ≠ 0)}
  have localLimit (q : Q) : Tendsto (fun n => μ.real (err q n)) atTop (𝓝 0) := by
    by_cases h : rho q = 0
    · simpa [err,h] using bicFalseAddition μ (r q) (C q)
        (fun n => by simpa [h] using integrable q n) (nullBound q h)
    · simpa [err,h,not_lt] using bicMissedAddition μ (r q) (rho q) h (integrable q) (signalMSE q h)
  have upper : Tendsto (fun n => ∑ q, μ.real (err q n)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun q _ => localLimit q)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · apply Eventually.of_forall
    intro n
    have sub : {w | ∃ q, w ∈ err q n} ⊆ ⋃ q, err q n := by
      rintro w ⟨q,h⟩
      exact Set.mem_iUnion.mpr ⟨q,h⟩
    exact (measureReal_mono sub).trans (measureReal_iUnion_fintype_le (μ := μ) (fun q => err q n))
open Matrix
open scoped Classical

/-- Residual variance of v after linear regression on the parent set P,
computed from the covariance matrix by eliminating the parent block. -/
noncomputable def regressionVariance {V : Type*} (S : Matrix V V ℝ)
    (P : Finset V) (v : V) : ℝ :=
  let A := S.submatrix (fun i : P => i.val) (fun i : P => i.val)
  let B : Matrix P Unit ℝ := fun i _ => S i.val v
  let C : Matrix Unit P ℝ := fun _ j => S v j.val
  S v v - (C * A⁻¹ * B) () ()

noncomputable def covarianceMinor {V : Type*} (S : Matrix V V ℝ)
    (P : Finset V) : ℝ := (S.submatrix (fun i : P => i.val) (fun i : P => i.val)).det

private noncomputable def insertOrder {V : Type*} (P : Finset V) (v : V) (absent : v ∉ P) :
    (P ⊕ Unit) ≃ (insert v P : Finset V) where
  toFun := Sum.elim (fun i => ⟨i.val,Finset.mem_insert_of_mem i.property⟩)
    (fun _ => ⟨v,Finset.mem_insert_self _ _⟩)
  invFun i := if h : i.val = v then Sum.inr () else Sum.inl ⟨i.val,(Finset.mem_insert.mp i.property).resolve_left h⟩
  left_inv i := by
    cases i with
    | inl i => have ne : i.val ≠ v := fun e => absent (e ▸ i.property); simp [ne]
    | inr i => cases i; simp
  right_inv i := by
    dsimp only
    split <;> apply Subtype.ext <;> simp_all

/-- The log minor increment is the log residual variance for every parent
set, including the empty one. -/
theorem regressionVarianceIncrement {V : Type*} (S : Matrix V V ℝ)
    (P : Finset V) (v : V) (absent : v ∉ P) (pos : 0 < covarianceMinor S P)
    (larger : 0 < covarianceMinor S (insert v P)) :
    Real.log (regressionVariance S P v) =
      Real.log (covarianceMinor S (insert v P)) - Real.log (covarianceMinor S P) := by
  let A := S.submatrix (fun i : P => i.val) (fun i : P => i.val)
  let B : Matrix P Unit ℝ := fun i _ => S i.val v
  let C : Matrix Unit P ℝ := fun _ j => S v j.val
  let D : Matrix Unit Unit ℝ := fun _ _ => S v v
  let J := S.submatrix (fun i : (insert v P : Finset V) => i.val) (fun i : (insert v P : Finset V) => i.val)
  let e := insertOrder P v absent
  have blocks : J.submatrix e e = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  letI : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr pos.ne')
  have factor := Matrix.det_fromBlocks₁₁ A B C D
  rw [← blocks,Matrix.det_submatrix_equiv_self,Matrix.invOf_eq_nonsing_inv,Matrix.det_unique (D - C * A⁻¹ * B)] at factor
  change covarianceMinor S (insert v P) = covarianceMinor S P * regressionVariance S P v at factor
  have residual : regressionVariance S P v = covarianceMinor S (insert v P) / covarianceMinor S P :=
    (eq_div_iff pos.ne').2 (by rw [factor,mul_comm])
  rw [residual,Real.log_div larger.ne' pos.ne']

/-- Gaussian BIC up to terms constant across DAGs on the same data. -/
noncomputable def gaussianDAGScore {V : Type*} [Fintype V]
    (S : Matrix V V ℝ) (n : ℝ) (G : SimpleGraph V) (r : V → ℕ) : ℝ := by
  classical
  exact ∑ v, let P := Finset.univ.filter (fun u => rankArrow G.Adj r u v);
             -(n/2)*Real.log (regressionVariance S P v) - (Real.log n/2)*P.card

theorem gaussianClassBIC {V : Type*} [Fintype V] (S : Matrix V V ℝ)
    (positive : ∀ P, 0 < covarianceMinor S P) (n : ℝ) (G : SimpleGraph V)
    (trip : V → V → V → Prop) (r t : V → ℕ) (hr : matchesColliders G.Adj trip r)
    (ht : matchesColliders G.Adj trip t) : gaussianDAGScore S n G r = gaussianDAGScore S n G t := by
  classical
  let H := fun P => -(n/2)*Real.log (covarianceMinor S P)
  have score (q : V → ℕ) : gaussianDAGScore S n G q = incrementScore G q H (Real.log n/2) := by
    apply Finset.sum_congr rfl
    intro v _
    let P := Finset.univ.filter (fun u => rankArrow G.Adj q u v)
    have absent : v ∉ P := fun h => (Finset.mem_filter.mp h).2.2.false
    change -(n/2)*Real.log (regressionVariance S P v) - _ = H (insert v P) - H P - _
    rw [regressionVarianceIncrement S P v absent (positive _) (positive _)]
    dsimp [H]
    ring
  rw [score,score]
  exact equivalentIncrementScore G trip r t hr ht H _

/-- Gaussian one-parent additions on the same n observations are ranked by
squared partial correlation when their residual variance ratios are 1-r². -/
theorem bicAdditionOrdering (n r s : ℝ) (hn : 0 < n)
    (hr : 0 < 1-r^2) (hs : 0 < 1-s^2) :
    let gain := fun z : ℝ => -(n/2)*Real.log (1-z^2) - Real.log n/2
    gain r < gain s ↔ r^2 < s^2 := by
  dsimp
  have negative : -(n/2) < 0 := by linarith
  rw [sub_lt_sub_iff_right, mul_lt_mul_left_of_neg negative, Real.log_lt_log_iff hs hr]
  constructor <;> intro h <;> linarith

open scoped RealInnerProductSpace

/-- After residualizing both columns on the old parent space, fitting the
new coefficient reduces the least-squares objective by squared partial
correlation times the original residual sum of squares. The excess at
any competing coefficient and parent fit is a sum of squares. -/
theorem gaussianParentRSS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) (x y : E) (orthX : ∀ p ∈ P, ⟪x,p⟫ = 0)
    (orthY : ∀ p ∈ P, ⟪y,p⟫ = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    let b := ⟪x,y⟫ / ‖x‖^2
    let r := ⟪x,y⟫ / (‖x‖*‖y‖)
    ∀ (p : P) (t : ℝ), ‖y - t • x - (p : E)‖^2 =
      ‖y‖^2*(1-r^2) + ‖x‖^2*(t-b)^2 + ‖(p:E)‖^2 := by
  intro b r p t
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    orthY _ p.property,orthX _ p.property,mul_zero,sub_zero,real_inner_comm y x,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  dsimp [b,r]
  rw [show ⟪y,x⟫ = ⟪x,y⟫ from real_inner_comm _ _]
  field_simp [norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]
  <;> ring
end CausalEconometrics.Discovery

namespace CausalEconometrics.Discovery

/-- A greedy search that accepts only score improvements cannot revisit a class. -/
theorem improvingClassSearchBound {Class : Type*} [Fintype Class] {steps : ℕ}
    (visit : Fin (steps + 1) → Class) (score : Class → ℝ)
    (improves : ∀ i : Fin steps, score (visit i.castSucc) < score (visit i.succ)) :
    Function.Injective visit ∧ steps + 1 ≤ Fintype.card Class := by
  have ordered : StrictMono (score ∘ visit) := Fin.strictMono_iff_lt_succ.mpr improves
  have distinct : Function.Injective visit := fun _ _ h => ordered.injective (congrArg score h)
  exact ⟨distinct, by simpa using Fintype.card_le_of_injective visit distinct⟩

end CausalEconometrics.Discovery
namespace CausalEconometrics.Discovery
variable {V : Type*} [DecidableEq V]

/-- Scores realized by adding vertices in topological order. -/
inductive OrderedDAGScore (nodeScore : V → Finset V → ℝ) : Finset V → ℝ → Prop
  | empty : OrderedDAGScore nodeScore ∅ 0
  | extend {s v p a} : OrderedDAGScore nodeScore s a → v ∉ s → p ⊆ s →
      OrderedDAGScore nodeScore (insert v s) (a + nodeScore v p)

/-- The subset recurrence returns an attainable global maximum. -/
theorem subsetDAGScoreOptimal (nodeScore : V → Finset V → ℝ) (best : Finset V → ℝ)
    (base : best ∅ = 0)
    (upper : ∀ s v p, v ∉ s → p ⊆ s → best s + nodeScore v p ≤ best (insert v s))
    (attains : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, ∃ p ⊆ s.erase v,
        best s = best (s.erase v) + nodeScore v p) (s : Finset V) :
    OrderedDAGScore nodeScore s (best s) ∧
      ∀ a, OrderedDAGScore nodeScore s a → a ≤ best s := by
  constructor
  · induction s using Finset.strongInductionOn
    rename_i s ih
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [base]
      exact .empty
    · obtain ⟨v, hv, p, hp, heq⟩ := attains s hs
      have prev := ih (s.erase v) (Finset.erase_ssubset hv)
      have next := OrderedDAGScore.extend prev (Finset.not_mem_erase v s) hp
      rwa [Finset.insert_erase hv, ← heq] at next
  · intro a h
    induction h with
    | empty => exact base.ge
    | extend _ hv hp ih => exact (add_le_add_right ih _).trans (upper _ _ _ hv hp)
end CausalEconometrics.Discovery
namespace CausalEconometrics.Discovery

/-- Every parent table respecting a topological rank contributes its actual
sum of local scores to the subset search on any parent-closed vertex set. -/
theorem rankedParentTableScore {V : Type*} [DecidableEq V]
    (parents : V → Finset V) (rank : V → ℕ)
    (ordered : ∀ v u, u ∈ parents v → rank u < rank v)
    (localScore : V → Finset V → ℝ) (s : Finset V)
    (closed : ∀ v ∈ s, parents v ⊆ s) :
    OrderedDAGScore localScore s (∑ v ∈ s, localScore v (parents v)) := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using OrderedDAGScore.empty (nodeScore := localScore)
  obtain ⟨last, hlast, highest⟩ := s.exists_max_image rank hs
  have excludes (v : V) (hv : v ∈ s) : parents v ⊆ s.erase last := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, closed v hv hu⟩
    rintro rfl
    exact (Nat.not_lt_of_ge (highest v hv)) (ordered v u hu)
  have prev := ih (s.erase last) (Finset.erase_ssubset hlast)
    (fun v hv => excludes v (Finset.mem_of_mem_erase hv))
  have next := OrderedDAGScore.extend prev (Finset.not_mem_erase last s) (excludes last hlast)
  rwa [Finset.insert_erase hlast, Finset.sum_erase_add _ _ hlast] at next

/-- Each attainable score has a concrete acyclic parent table as witness. -/
theorem orderedScoreHasParentTable {V : Type*} [DecidableEq V]
    {f : V → Finset V → ℝ} {s : Finset V} {a : ℝ} (h : OrderedDAGScore f s a) :
    ∃ (p : V → Finset V) (r : V → ℕ), (∀ v ∈ s, p v ⊆ s) ∧
      (∀ v ∈ s, ∀ u ∈ p v, r u < r v) ∧ a = ∑ v ∈ s, f v (p v) := by
  induction h with
  | empty => exact ⟨fun _ => ∅, fun _ => 0, by simp, by simp, by simp⟩
  | @extend s v newParents a _ fresh subset ih =>
    obtain ⟨p,r,closed,ordered,score⟩ := ih
    let q := Function.update p v newParents
    let t := Function.update r v (s.sup r + 1)
    refine ⟨q,t,?_,?_,?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa [q] using subset.trans (Finset.subset_insert _ _)
      · simpa [q, Function.update_of_ne (ne_of_mem_of_not_mem hw fresh)] using
          (closed w hw).trans (Finset.subset_insert v s)
    · intro w hw u hu
      rcases Finset.mem_insert.mp hw with rfl | hw
      · have hp : u ∈ newParents := by simpa [q] using hu
        have hus := subset hp
        simpa [t, Function.update_of_ne (ne_of_mem_of_not_mem hus fresh)] using
          Nat.lt_succ_of_le (Finset.le_sup (f := r) hus)
      · have hwv := ne_of_mem_of_not_mem hw fresh
        have hp : u ∈ p w := by simpa [q, Function.update_of_ne hwv] using hu
        have huv := ne_of_mem_of_not_mem (closed w hw hp) fresh
        simpa [t, Function.update_of_ne hwv, Function.update_of_ne huv] using ordered w hw u hp
    · rw [Finset.sum_insert fresh, score, add_comm]
      congr 1
      · simp [q]
      · exact Finset.sum_congr rfl fun w hw => by
          simp [q, Function.update_of_ne (ne_of_mem_of_not_mem hw fresh)]
/-- The centered synthetic data used for PISA GES have the target Gram
matrix after whitening and recolouring. The scalar is the covariance divisor. -/
theorem syntheticCovarianceGram {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (Z : Matrix I V ℝ) (R W C : Matrix V V ℝ) (d : ℝ)
    (sample : Z.transpose * Z = d • (R.transpose * R))
    (whiten : R * W = 1) :
    (Z * (W * C)).transpose * (Z * (W * C)) = d • (C.transpose * C) := by
  have gram : (Z * (W * C)).transpose * (Z * (W * C)) =
      (W * C).transpose * (Z.transpose * Z) * (W * C) := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [gram, sample, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    _ = (R * (W * C)).transpose * (R * (W * C)) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc R, whiten, Matrix.one_mul]

end CausalEconometrics.Discovery
