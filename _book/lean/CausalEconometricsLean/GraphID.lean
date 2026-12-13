import CausalEconometricsLean.GraphIdentification

namespace CausalEconometrics.GraphID

/-- Vertices must occur once in topological order. Each bidirected edge
is stored once, in either orientation. -/
structure ADMG where
  vertices : List Nat
  directed : List (Nat × Nat)
  bidirected : List (Nat × Nat)
  deriving Repr, DecidableEq

inductive Expr where
  | joint
  | sumOut (indices : List Nat) (body : Expr)
  | product (terms : List Expr)
  | ratio (numerator denominator : Expr)
  deriving Repr, Inhabited

inductive Failure where
  | hedge (outer inner : List Nat)
  | exhausted
  | missingDistrict
  deriving Repr, DecidableEq

private def closure (vs seed : List Nat) (edge : Nat → Nat → Bool) : List Nat :=
  vs.length.fold (fun _ _ seen => vs.filter fun v =>
    seen.contains v || seen.any (edge v)) seed

def ancestors (g : ADMG) (vs y : List Nat) : List Nat :=
  closure vs y fun v w => g.directed.contains (v,w)

def districts (g : ADMG) (vs : List Nat) : List (List Nat) :=
  (vs.map fun v => closure vs [v] fun a b =>
    g.bidirected.contains (a,b) || g.bidirected.contains (b,a)).eraseDups

private def minus (vs xs : List Nat) := vs.filter fun v => !xs.contains v

private def marginal (xs : List Nat) (p : Expr) : Expr :=
  if xs.isEmpty then p else .sumOut xs p

/-- Extract a district kernel from the chain rule in the inherited order. -/
private def kernel (vs s : List Nat) (p : Expr) : Expr :=
  .product (s.map fun v =>
    let before := vs.takeWhile (· != v)
    .ratio (marginal (minus vs (before ++ [v])) p) (marginal (minus vs before) p))

/-- Recursive ID on a supplied kernel. Fuel is a recursion guard with a
distinct error, so exhaustion never counts as nonidentification. -/
def identify (g : ADMG) : Nat → List Nat → List Nat → List Nat → Expr → Except Failure Expr
  | 0, _, _, _, _ => .error .exhausted
  | n+1, vs, y, x, p => do
    if x.isEmpty then return marginal (minus vs y) p
    let an := ancestors g vs y
    if an != vs then
      return ← identify g n an y (x.filter an.contains) (marginal (minus vs an) p)
    let remaining := minus vs x
    let w := minus remaining (ancestors g remaining y)
    if !w.isEmpty then return ← identify g n vs y (x ++ w) p
    let parts := districts g remaining
    if parts.length > 1 then
      let factors ← parts.mapM fun s => identify g n vs s (minus vs s) p
      return marginal (minus remaining y) (.product factors)
    let allParts := districts g vs
    if allParts == [vs] then throw (.hedge vs remaining)
    if allParts.contains remaining then
      return marginal (minus remaining y) (kernel vs remaining p)
    match allParts.find? (fun t => remaining.all t.contains) with
    | some t => identify g n t y (x.filter t.contains) (kernel vs t p)
    | none => throw .missingDistrict

def frontDoorGraph : ADMG := ⟨[0,1,2], [(0,1),(1,2)], [(0,2)]⟩
def bowGraph : ADMG := ⟨[0,1], [(0,1)], [(0,1)]⟩

theorem bowHedge : (match identify bowGraph 8 [0,1] [1] [0] .joint with | .error e => some e | .ok _ => none) = some (.hedge [0,1] [1]) := by decide

theorem frontDoorSucceeds :
    (identify frontDoorGraph 8 [0,1,2] [2] [0] .joint).isOk = true := by decide

/-- Exact output of ID in Chapter 3, with 0 = treatment, 1 = mediator,
2 = outcome. The inner sum binds its own treatment value. -/
theorem frontDoorExpression :
    let am := Expr.sumOut [2] .joint
    let mediator := Expr.ratio am (.sumOut [1] am)
    let treatment := Expr.ratio (.sumOut [1,2] .joint) (.sumOut [0,1,2] .joint)
    let outcome := Expr.ratio .joint am
    identify frontDoorGraph 8 [0,1,2] [2] [0] .joint =
      .ok (.sumOut [1] (.product [.product [mediator],
        .sumOut [0] (.product [treatment, outcome])])) := by rfl

/-- Sum a finite table over a list of coordinates, rebinding each
coordinate locally. -/
noncomputable def sumCoordinates {K : Type*} [Fintype K] :
    List Nat → ((Nat → K) → ℝ) → (Nat → K) → ℝ
  | [], f, z => f z
  | i :: is, f, z => ∑ k, sumCoordinates is f (Function.update z i k)

noncomputable def Expr.eval {K : Type*} [Fintype K] (p : (Nat → K) → ℝ) :
    Expr → (Nat → K) → ℝ
  | .joint, z => p z
  | .ratio a b, z => a.eval p z / b.eval p z
  | .sumOut is a, z => sumCoordinates is (a.eval p) z
  | .product terms, z => (terms.map fun t => t.eval p z).prod

/-- For a normalized joint table, the value of the returned formula is
the standard front-door functional, at every treatment and outcome. -/
theorem frontDoorValue {K : Type*} [Fintype K] (p : (Nat → K) → ℝ)
    (normalized : ∀ z, sumCoordinates [0,1,2] p z = 1) (z : Nat → K) :
    let am := sumCoordinates [2] p
    let arm := sumCoordinates [1,2] p
    (identify frontDoorGraph 8 [0,1,2] [2] [0] .joint).toOption.map
      (fun e => e.eval p z) = some
      (∑ m, let zm := Function.update z 1 m;
            (am zm / arm zm) * ∑ a, let za := Function.update zm 0 a;
                                     arm za * (p za / am za)) := by
  rw [frontDoorExpression]
  have norm := normalized
  simp only [sumCoordinates] at norm
  dsimp only
  simp only [Except.toOption, Option.map, Expr.eval, sumCoordinates,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, norm, div_one]

/-- End-to-end finite front-door calculation on the graph used by ID.
The observed input is constructed from the latent treatment, mediator,
and outcome law. Its marginal tables are derived by normalization. -/
theorem frontDoorModelValue {K U : Type*} [Fintype K] [Fintype U]
    (joint : U → K → ℝ) (med : K → K → ℝ) (out : U → K → K → ℝ)
    (total : ∑ a, ∑ u, joint u a = 1)
    (medTotal : ∀ a, ∑ m, med a m = 1) (outTotal : ∀ u m, ∑ y, out u m y = 1)
    (armPos : ∀ a, 0 < ∑ u, joint u a) (medPos : ∀ a m, 0 < med a m)
    (z : Nat → K) :
    let p := fun a : Nat → K => ∑ u, joint u (a 0) * med (a 0) (a 1) * out u (a 1) (a 2)
    (identify frontDoorGraph 8 [0,1,2] [2] [0] .joint).toOption.map
      (fun e => e.eval p z) =
      some (∑ m, med (z 0) m * ∑ u, (∑ a, joint u a) * out u m (z 2)) := by
  intro p
  have am (a : Nat → K) : sumCoordinates [2] p a = ∑ u, joint u (a 0) * med (a 0) (a 1) := by
    simp only [sumCoordinates, p, Function.update_self,
      Function.update_of_ne (by decide : (0:Nat) ≠ 2), Function.update_of_ne (by decide : (1:Nat) ≠ 2)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, outTotal, mul_one]
  have arm (a : Nat → K) : sumCoordinates [1,2] p a = ∑ u, joint u (a 0) := by
    change (∑ m, sumCoordinates [2] p (Function.update a 1 m)) = _
    simp_rw [am]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0:Nat) ≠ 1)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, medTotal, mul_one]
  have norm (a : Nat → K) : sumCoordinates [0,1,2] p a = 1 := by
    change (∑ x, sumCoordinates [1,2] p (Function.update a 0 x)) = 1
    simpa only [arm, Function.update_self] using total
  rw [frontDoorValue p norm]
  simp only [am, arm, p, Function.update_self, Function.update_of_ne (by decide : (0:Nat) ≠ 1),
    Function.update_of_ne (by decide : (1:Nat) ≠ 0), Function.update_of_ne (by decide : (2:Nat) ≠ 0),
    Function.update_of_ne (by decide : (2:Nat) ≠ 1)]
  simp_rw [← Finset.sum_mul, mul_div_cancel_left₀ _ (armPos _).ne']
  exact congrArg some (by simpa only [← Finset.sum_mul] using
    GraphIdentification.frontDoor joint med (fun u m => out u m (z 2)) (z 0) armPos medPos)

set_option maxHeartbeats 1600000 in
/-- End-to-end back-door adjustment for the observed common-cause DAG.
Only the queried arm needs support at positive-mass baseline profiles. -/
theorem backDoorModelValue {K : Type*} [Fintype K]
    (base : K → ℝ) (arm : K → K → ℝ) (out : K → K → K → ℝ)
    (armTotal : ∀ x, ∑ a, arm x a = 1) (outTotal : ∀ x a, ∑ y, out x a y = 1)
    (z : Nat → K) (support : ∀ x, base x ≠ 0 → arm x (z 1) ≠ 0) :
    let g : ADMG := ⟨[0,1,2], [(0,1),(0,2),(1,2)], []⟩
    let p := fun a : Nat → K => base (a 0) * arm (a 0) (a 1) * out (a 0) (a 1) (a 2)
    (identify g 8 [0,1,2] [2] [1] .joint).toOption.map (fun e => e.eval p z) =
      some (∑ x, base x * out x (z 1) (z 2)) := by
  intro g p
  have returned : identify g 8 [0,1,2] [2] [1] .joint = .ok
      (.sumOut [0] (.product [.sumOut [1,2] .joint,
        .product [.ratio .joint (.sumOut [2] .joint)]])) := by rfl
  have cell (v : Nat → K) : sumCoordinates [2] p v = base (v 0) * arm (v 0) (v 1) := by
    simp only [sumCoordinates, p, Function.update_self, Function.update_of_ne (by decide : (0:Nat) ≠ 2),
      Function.update_of_ne (by decide : (1:Nat) ≠ 2), ← Finset.mul_sum, outTotal, mul_one]
  have baseline (v : Nat → K) : sumCoordinates [1,2] p v = base (v 0) := by
    change (∑ a, sumCoordinates [2] p (Function.update v 1 a)) = _
    simp only [cell, Function.update_self, Function.update_of_ne (by decide : (0:Nat) ≠ 1),
      ← Finset.mul_sum, armTotal, mul_one]
  rw [returned]
  simp only [Except.toOption, Option.map, Expr.eval, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Option.some.injEq]
  have unroll (f : (Nat → K) → ℝ) :
      sumCoordinates [0] f z = ∑ x, f (Function.update z 0 x) := rfl
  rw [unroll]
  have jointEval : Expr.eval p .joint = p := funext fun a => by simp [Expr.eval]
  simp only [Expr.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, jointEval]
  apply Finset.sum_congr rfl
  intro x _
  simp only [baseline, cell, p, Function.update_self, Function.update_of_ne (by decide : (1:Nat) ≠ 0),
    Function.update_of_ne (by decide : (2:Nat) ≠ 0)]
  by_cases zero : base x = 0
  · simp [zero]
  · field_simp [zero, support x zero]

/-- The W augmentation step of ID on W → A → Y. W is an ancestor
before intervention, but ceases to reach Y after A is removed. -/
theorem upstreamIntervention (fuel : Nat) (p : Expr) :
    let graph : ADMG := ⟨[0,1,2], [(0,1),(1,2)], []⟩;
    identify graph (fuel+1) [0,1,2] [2] [1] p =
      identify graph fuel [0,1,2] [2] [1,0] p := by
  let g : ADMG := ⟨[0,1,2], [(0,1),(1,2)], []⟩
  change (do return ← identify g fuel [0,1,2] [2] [1,0] p) = identify g fuel [0,1,2] [2] [1,0] p
  cases identify g fuel [0,1,2] [2] [1,0] p <;> rfl

/-- Truncated factorization on the same chain. Dividing out the
conditional treatment law leaves the outcome kernel and the upstream
distribution. Marginalizing W gives the outcome law under do(A). -/
theorem upstreamValue {K : Type*} [Fintype K] (pw pa py : K → ℝ) (θ : ℝ)
    (norm : ∑ w, pw w = 1) (positive : ∀ w, pw w ≠ 0 → pa w ≠ 0)
    (invariant : ∀ w, pw w ≠ 0 → py w = θ) :
    (∑ w, (pw w * pa w * py w) / pa w) = θ := by
  calc
    _ = ∑ w, pw w * θ := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : pw w = 0
      · simp [h]
      · rw [invariant w h]
        field_simp [positive w h]
        ring
    _ = θ := by rw [← Finset.sum_mul, norm, one_mul]

/-- At a fixed assignment, successive positive prefix marginals give
the joint mass by multiplying their conditional ratios. The terminal
joint mass itself may vanish. -/
theorem prefixChain (mass : Nat → ℝ) (n : Nat) (start : mass 0 = 1)
    (support : ∀ i < n, mass i ≠ 0) :
    (∏ i ∈ Finset.range n, mass (i+1)/mass i) = mass n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => support i (Nat.lt_succ_of_lt hi))]
    field_simp [support n (Nat.lt_succ_self n)]

/-- For the actual symbolic kernel constructor, partitioning the ordered
chain factors among districts leaves their joint product unchanged.
Each district retains the full graph order for computing its ratios. -/
theorem districtProduct {K : Type*} [Fintype K] (vs : List Nat)
    (parts : List (List Nat)) (partition : parts.flatten.Perm vs)
    (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K) :
    (Expr.product (parts.map fun s => kernel vs s e)).eval p z =
      (kernel vs vs e).eval p z := by
  let factor := fun v =>
    let before := vs.takeWhile (· != v)
    (marginal (minus vs (before ++ [v])) e).eval p z /
      (marginal (minus vs before) e).eval p z
  simp only [kernel, Expr.eval, List.map_map, Function.comp_def]
  change (parts.map (fun s => (s.map factor).prod)).prod = (vs.map factor).prod
  rw [← (partition.map factor).prod_eq]
  clear partition
  induction parts with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append, List.prod_append]
    rw [ih]

/-- Fix the observed values and intervened parent inputs in a finite
structural model. District d has private latent-vector law w d and local
likelihood factors k for its surviving vertices. Independent district
disturbances give a product law. Marginalizing that law therefore gives
a product of truncated district kernels. -/
theorem latentDistrictFactorization {D : Type*} [Fintype D] [DecidableEq D]
    {U V : D → Type*} [∀ d, Fintype (U d)] [∀ d, Fintype (V d)]
    (kept : ∀ d, Finset (V d)) (w : ∀ d, U d → ℝ)
    (k : ∀ d, V d → U d → ℝ) :
    (∑ u : ∀ d, U d, (∏ d, w d (u d)) * ∏ d, ∏ v ∈ kept d, k d v (u d)) =
    ∏ d, ∑ h, w d h * ∏ v ∈ kept d, k d v h := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact (Finset.prod_mul_distrib).symm

/-- When adjoining a vertex changes only its district kernel, the
observed prefix ratio equals that district's update. The new prefix may
have zero mass; only the conditioning prefix needs support. -/
theorem districtUpdate {D : Type*} [Fintype D] [DecidableEq D] (owner : D)
    (before after : D → ℝ) (unchanged : ∀ d, d ≠ owner → after d = before d)
    (support : (∏ d, before d) ≠ 0) :
    (∏ d, after d)/(∏ d, before d) = after owner / before owner := by
  let others := Finset.univ.erase owner
  have same : others.prod after = others.prod before := by
    apply Finset.prod_congr rfl
    intro d hd
    exact unchanged d (Finset.mem_erase.mp hd).1
  have split (f : D → ℝ) : others.prod f * f owner = ∏ d, f d :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ owner)
  have nz := support
  rw [← split before] at nz
  rw [← split after, ← split before, same]
  field_simp [left_ne_zero_of_mul nz, right_ne_zero_of_mul nz]
  ring

/-- Multiply the observed prefix ratios belonging to a single district,
allowing any interleaving in the vertex order. The final district kernel
may vanish. Only prefixes used as denominators require support. -/
theorem districtChain {D : Type*} [Fintype D] [DecidableEq D]
    (owner : Nat → D) (factor : Nat → D → ℝ) (n : Nat) (d : D)
    (initial : factor 0 d = 1)
    (locality : ∀ i < n, ∀ j, j ≠ owner i → factor (i+1) j = factor i j)
    (support : ∀ i < n, (∏ j, factor i j) ≠ 0) :
    (∏ i ∈ Finset.range n, if owner i = d then
      (∏ j, factor (i+1) j)/(∏ j, factor i j) else 1) = factor n d := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => locality i (by omega))
      (fun i hi => support i (by omega))]
    by_cases h : owner n = d
    · rw [if_pos h, districtUpdate (owner n) _ _ (locality n (by omega))
        (support n (by omega)), h]
      have nz : factor n d ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp (support n (by omega))) d (Finset.mem_univ d)
      field_simp [nz]
    · rw [if_neg h, mul_one, locality n (by omega) d (Ne.symm h)]

/-- A district's prefix likelihood, marginal over its latent vector.
Each local likelihood is evaluated at the fixed observed assignment. -/
noncomputable def latentPrefix {D : Type*} [DecidableEq D] {U : Type*} [Fintype U]
    (owner : Nat → D) (w : D → U → ℝ) (k : Nat → U → ℝ) (n : Nat) (d : D) : ℝ :=
  ∑ h, w d h * ∏ i ∈ Finset.range n, if owner i = d then k i h else 1

/-- Summing over the joint hidden assignment factorizes every observed
prefix when district disturbances are independent and each local likelihood
uses the disturbance belonging to its own district. -/
theorem latentJointPrefix {D U : Type*} [Fintype D] [DecidableEq D] [Fintype U]
    (owner : Nat → D) (w : D → U → ℝ) (k : Nat → U → ℝ) (n : Nat) :
    (∑ h : D → U, (∏ d, w d (h d)) * ∏ i ∈ Finset.range n, k i (h (owner i))) =
      ∏ d, latentPrefix owner w k n d := by
  classical
  unfold latentPrefix
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.range n)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp

theorem latentPrefixChain {D U : Type*} [Fintype D] [DecidableEq D] [Fintype U]
    (owner : Nat → D) (w : D → U → ℝ) (k : Nat → U → ℝ) (n : Nat) (d : D)
    (normalized : ∀ j, ∑ h, w j h = 1)
    (support : ∀ i < n, (∏ j, latentPrefix owner w k i j) ≠ 0) :
    (∏ i ∈ Finset.range n, if owner i = d then
      (∏ j, latentPrefix owner w k (i+1) j)/(∏ j, latentPrefix owner w k i j) else 1) =
    ∑ h, w d h * ∏ i ∈ Finset.range n, if owner i = d then k i h else 1 := by
  apply districtChain owner (latentPrefix owner w k) n d _ _ support
  · simp [latentPrefix, normalized]
  · intro i _ j hj
    simp [latentPrefix, Finset.prod_range_succ, Ne.symm hj]

/-- Histories are stored newest first. A local probability can depend on
the entire earlier observed history and the latent state. -/
noncomputable def historyLikelihood {U K : Type*} (k : U → List K → K → ℝ)
    (u : U) : List K → ℝ
  | [] => 1
  | x :: past => historyLikelihood k u past * k u past x

/-- Marginalize a complete observed table over the next n observations. -/
noncomputable def futureSum {K : Type*} [Fintype K] (table : List K → ℝ) :
    Nat → List K → ℝ
  | 0, past => table past
  | n+1, past => ∑ x, futureSum table n (x :: past)

/-- For a finite latent mixture, marginalization over all future outcomes
recovers the observed prefix law. Local normalization is the only
cancellation used. Zero-probability histories need no division. -/
theorem marginalHistory {U K : Type*} [Fintype U] [Fintype K]
    (w : U → ℝ) (k : U → List K → K → ℝ)
    (normalized : ∀ u past, ∑ x, k u past x = 1) (n : Nat) (past : List K) :
    futureSum (fun xs => ∑ u, w u * historyLikelihood k u xs) n past =
      ∑ u, w u * historyLikelihood k u past := by
  induction n generalizing past with
  | zero => rfl
  | succ n ih =>
    simp only [futureSum, ih, historyLikelihood]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, normalized, mul_one]

/-- Translate summation over distinct graph coordinates into successive
history extensions. The assignment outside the remaining vertices is
represented by the fixed past, stored newest first. -/
theorem coordinateHistory {K : Type*} [Fintype K] (table : List K → ℝ)
    (vs : List Nat) (unique : vs.Nodup) (z : Nat → K) (past : List K) :
    sumCoordinates vs (fun a => table ((vs.map a).reverse ++ past)) z =
      futureSum table vs.length past := by
  induction vs generalizing past z with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    simp only [sumCoordinates, List.length_cons, futureSum, List.map_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Finset.sum_congr rfl
    intro x _
    rw [← ih distinct (Function.update z v x) (x :: past)]
    have fixed (is : List Nat) (h : v ∉ is) (a : Nat → K) (f : (Nat → K) → ℝ) :
        sumCoordinates is (fun b => f (Function.update b v (a v))) a = sumCoordinates is f a := by
      induction is generalizing a with
      | nil => simp [sumCoordinates]
      | cons i is step =>
        simp only [sumCoordinates]
        apply Finset.sum_congr rfl
        intro k _
        have ne : v ≠ i := fun eq => h (by simp [eq])
        simpa [Function.update_of_ne ne] using step (fun hm => h (List.mem_cons_of_mem _ hm))
          (Function.update a i k)
    let a := Function.update z v x
    rw [← fixed vs fresh a (fun b => table ((vs.map b).reverse ++ b v :: past))]
    simp only [a, Function.update_self]
    congr 1
    funext b
    have same : vs.map (Function.update b v x) = vs.map b := by
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ v := fun eq => fresh (eq ▸ hi)
      exact Function.update_of_ne ne _ _
    rw [same]

/-- Evaluation of the actual ID sum-out expression on a finite mixture
table encoded in the chosen graph order. -/
theorem observedHistoryValue {U K : Type*} [Fintype U] [Fintype K]
    (w : U → ℝ) (k : U → List K → K → ℝ) (normalized : ∀ u h, ∑ x, k u h x = 1)
    (vs : List Nat) (unique : vs.Nodup) (z : Nat → K) (past : List K) :
    (Expr.sumOut vs .joint).eval
      (fun a => ∑ u, w u * historyLikelihood k u ((vs.map a).reverse ++ past)) z =
      ∑ u, w u * historyLikelihood k u past := by
  simp only [Expr.eval]
  rw [show ∀ (p : (Nat → K) → ℝ), Expr.eval p .joint = p by intro p; funext a; simp [Expr.eval]]
  exact (coordinateHistory (fun xs => ∑ u, w u * historyLikelihood k u xs)
    vs unique z past).trans (marginalHistory w k normalized _ _)

/-- Summing a suffix out of a single full joint table preserves the
earlier coordinates of the current assignment throughout elimination. -/
theorem jointHistoryPrefix {U K : Type*} [Fintype U] [Fintype K]
    (w : U → ℝ) (k : U → List K → K → ℝ)
    (normalized : ∀ u h, ∑ x, k u h x = 1)
    (past future : List Nat) (distinct : future.Nodup) (apart : past.Disjoint future)
    (z : Nat → K) :
    sumCoordinates future (fun a => ∑ u, w u *
      historyLikelihood k u (((past ++ future).map a).reverse)) z =
      ∑ u, w u * historyLikelihood k u (past.map z).reverse := by
  have freeze (is : List Nat) (h : past.Disjoint is)
      (f : (Nat → K) → List K → ℝ) (a : Nat → K) :
      sumCoordinates is (fun b => f b (past.map b)) a =
        sumCoordinates is (fun b => f b (past.map a)) a := by
    induction is generalizing a with
    | nil => rfl
    | cons v rest ih =>
      simp only [sumCoordinates]
      apply Finset.sum_congr rfl
      intro x _
      rw [ih (fun _ hm hr => h hm (List.mem_cons_of_mem _ hr))]
      have fixed : past.map (Function.update a v x) = past.map a := by
        apply List.map_congr_left
        intro j hj
        exact Function.update_of_ne (fun eq => h hj (by simp [eq])) _ _
      rw [fixed]
  simp only [List.map_append, List.reverse_append]
  rw [freeze future apart (fun b xs => ∑ u, w u *
    historyLikelihood k u ((future.map b).reverse ++ xs.reverse)) z]
  exact (coordinateHistory _ future distinct z _).trans (marginalHistory w k normalized _ _)

/-- At each decision the policy either retains the original mechanism or
assigns a specified value. Later mechanisms see that assigned value in
the history. Marginalizing future variables yields the policy prefix law. -/
theorem intervenedHistoryPrefix {U K : Type*} [Fintype U] [Fintype K] [DecidableEq K]
    (w : U → ℝ) (k : U → List K → K → ℝ)
    (normalized : ∀ u h, ∑ x, k u h x = 1)
    (policy : List K → Option K) (past future : List Nat)
    (distinct : future.Nodup) (apart : past.Disjoint future) (z : Nat → K) :
    let step := fun u h x => match policy h with
      | none => k u h x
      | some value => if x = value then (1 : ℝ) else 0
    sumCoordinates future (fun a => ∑ u, w u *
      historyLikelihood step u (((past ++ future).map a).reverse)) z =
      ∑ u, w u * historyLikelihood step u (past.map z).reverse := by
  intro step
  apply jointHistoryPrefix w step _ past future distinct apart z
  intro u h
  cases choice : policy h with
  | none => simpa [step, choice] using normalized u h
  | some value => simp [step, choice]

/-- Finite marginalization over distinct variables is independent of
the order in which the variables are eliminated. -/
theorem sumCoordinatesPerm {K : Type*} [Fintype K] {xs ys : List Nat}
    (perm : xs.Perm ys) (distinct : xs.Nodup) (p : (Nat → K) → ℝ) (z : Nat → K) :
    sumCoordinates xs p z = sumCoordinates ys p z := by
  induction perm generalizing z with
  | nil => rfl
  | cons a h ih =>
    simp only [sumCoordinates]
    exact Finset.sum_congr rfl fun x _ => ih (List.nodup_cons.mp distinct).2 _
  | swap a b tail =>
    have ne : b ≠ a := fun eq => (List.nodup_cons.mp distinct).1 (by simp [eq])
    simp only [sumCoordinates]
    rw [Finset.sum_comm]
    simp_rw [Function.update_comm ne]
  | trans h h' ih ih' =>
    exact (ih distinct z).trans (ih' (h.nodup_iff.mp distinct) z)

/-- The no-intervention branch returns the observed marginal for any
outcome subset, with any enumeration of the variables summed out. -/
theorem noInterventionValue {K : Type*} [Fintype K] (g : ADMG) (fuel : Nat)
    (vs y eliminated : List Nat) (unique : vs.Nodup)
    (order : (vs.filter (fun v => !y.contains v)).Perm eliminated)
    (p : (Nat → K) → ℝ) (z : Nat → K) :
    (identify g (fuel+1) vs y [] .joint).toOption.map (fun e => e.eval p z) =
      some (sumCoordinates eliminated p z) := by
  change some ((marginal (minus vs y) .joint).eval p z) = _
  have reorder := sumCoordinatesPerm order (unique.filter _) p z
  change sumCoordinates (minus vs y) p z = _ at reorder
  rw [← reorder]
  cases minus vs y with
  | nil => simp [marginal, Expr.eval, sumCoordinates]
  | cons i is =>
    simp only [marginal, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Expr.eval]
    congr 2
    funext a
    simp [Expr.eval]

private theorem marginalEval {K : Type*} [Fintype K] (xs : List Nat)
    (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K) :
    (marginal xs e).eval p z = sumCoordinates xs (e.eval p) z := by
  cases xs <;> simp [marginal, Expr.eval, sumCoordinates]

/-- Sound composition of successful district calls. The child equalities
must hold at every assignment visited by the outer marginalization. -/
theorem districtCallsValue {K : Type*} [Fintype K] (parts : List (List Nat))
    (call : List Nat → Except Failure Expr) (terms : List Expr)
    (success : parts.mapM call = .ok terms) (p : (Nat → K) → ℝ)
    (kernelValue : List Nat → (Nat → K) → ℝ)
    (correct : ∀ s ∈ parts, ∀ e, call s = .ok e → ∀ a, e.eval p a = kernelValue s a)
    (eliminate : List Nat) (z : Nat → K) :
    (marginal eliminate (.product terms)).eval p z =
      sumCoordinates eliminate (fun a => (parts.map (fun s => kernelValue s a)).prod) z := by
  rw [marginalEval]
  congr 1
  funext a
  simp only [Expr.eval]
  induction parts generalizing terms with
  | nil =>
    cases success
    rfl
  | cons s rest ih =>
    rw [List.mapM_cons] at success
    cases head : call s with
    | error err => simp [head, Bind.bind, Except.bind] at success
    | ok e =>
      cases tail : rest.mapM call with
      | error err => simp [head, tail, Bind.bind, Except.bind] at success
      | ok es =>
        simp only [head, tail, Bind.bind, Except.bind] at success
        have eq : e :: es = terms := Except.ok.inj success
        subst terms
        simp only [List.map_cons, List.prod_cons]
        rw [correct s (by simp) e head a, ih es tail (fun v hv => correct v (by simp [hv]))]

/-- If each recursive district call recovers its truncated latent kernel,
the returned parent expression evaluates to the intervention marginal
of the joint independent-disturbance model. Assigned parent inputs are
included in a; only surviving vertices contribute likelihood factors. -/
theorem districtCallsIntervention {K U : Type*} [Fintype K] [Fintype U]
    {n : Nat} (part : Fin n → List Nat) (call : List Nat → Except Failure Expr)
    (terms : List Expr) (success : (List.ofFn part).mapM call = .ok terms)
    (p : (Nat → K) → ℝ) (w : List Nat → U → ℝ) (k : Nat → (Nat → K) → U → ℝ)
    (correct : ∀ s ∈ List.ofFn part, ∀ e, call s = .ok e → ∀ a,
      e.eval p a = ∑ h, w s h * ∏ v ∈ s.toFinset, k v a h)
    (eliminate : List Nat) (z : Nat → K) :
    (marginal eliminate (.product terms)).eval p z =
      sumCoordinates eliminate (fun a => ∑ h : Fin n → U,
        (∏ j, w (part j) (h j)) * ∏ j, ∏ v ∈ (part j).toFinset, k v a (h j)) z := by
  rw [districtCallsValue _ call terms success p _ correct]
  congr 1
  funext a
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro h _
  exact Finset.prod_mul_distrib

/-- For a normalized latent history model, ID's actual marginal expression
evaluates to the latent likelihood of any initial segment of its vertex order. -/
theorem idHistoryMarginal {U K : Type*} [Fintype U] [Fintype K]
    (w : U → ℝ) (k : U → List K → K → ℝ) (normalized : ∀ u h, ∑ x, k u h x = 1)
    (past future : List Nat) (distinct : (past ++ future).Nodup) (z : Nat → K) :
    let vs := past ++ future
    let table := fun a : Nat → K => ∑ u, w u * historyLikelihood k u (vs.map a).reverse
    (marginal (minus vs past) .joint).eval table z =
      ∑ u, w u * historyLikelihood k u (past.map z).reverse := by
  intro vs table
  have parts := List.nodup_append.mp distinct
  have suffix : minus vs past = future := by
    simp only [vs, minus, List.filter_append]
    have empty : (past.filter fun v => !past.contains v) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      simp [hv]
    rw [empty, List.nil_append]
    apply List.filter_eq_self.mpr
    intro v hv
    simp [show v ∉ past from fun hp => parts.2.2 hp hv]
  rw [suffix, marginalEval]
  rw [show Expr.eval table .joint = table by funext a; simp [Expr.eval]]
  exact jointHistoryPrefix w k normalized past future parts.2.1 parts.2.2 z

/-- Prefix marginalization preserves a normalized history representation,
including for an expression produced by a previous recursive call. The
conclusion is a table identity, so it can serve as the next call's premise. -/
theorem recursiveHistoryPrefix {U K : Type*} [Fintype U] [Fintype K]
    (w : U → ℝ) (k : U → List K → K → ℝ) (normalized : ∀ u h, ∑ x, k u h x = 1)
    (past future : List Nat) (distinct : (past ++ future).Nodup)
    (e : Expr) (p : (Nat → K) → ℝ)
    (represented : ∀ a, e.eval p a =
      ∑ u, w u * historyLikelihood k u (((past ++ future).map a).reverse)) :
    ∀ z, (marginal (minus (past ++ future) past) e).eval p z =
      ∑ u, w u * historyLikelihood k u (past.map z).reverse := by
  intro z
  let joint := fun a : Nat → K =>
    ∑ u, w u * historyLikelihood k u (((past ++ future).map a).reverse)
  have eq : e.eval p = Expr.eval joint .joint := by
    funext a
    simpa only [Expr.eval] using represented a
  rw [marginalEval, eq, ← marginalEval]
  exact idHistoryMarginal w k normalized past future distinct z

/-- On a supported prefix, the next conditional factor in the observed
chain is a mixture of the local mechanisms with posterior disturbance weights. -/
theorem idHistoryConditional {U K : Type*} [Fintype U] [Fintype K]
    (w : U → ℝ) (k : U → List K → K → ℝ) (normalized : ∀ u h, ∑ x, k u h x = 1)
    (past future : List Nat) (v : Nat) (distinct : (past ++ v :: future).Nodup)
    (z : Nat → K) :
    let vs := past ++ v :: future
    let table := fun a : Nat → K => ∑ u, w u * historyLikelihood k u (vs.map a).reverse
    let h := (past.map z).reverse
    let mass := ∑ u, w u * historyLikelihood k u h
    let posterior := fun u => w u * historyLikelihood k u h / mass
    mass ≠ 0 → (∑ u, posterior u) = 1 ∧
      (Expr.ratio (marginal (minus vs (past ++ [v])) .joint)
        (marginal (minus vs past) .joint)).eval table z =
        ∑ u, posterior u * k u h (z v) := by
  intro vs table h mass posterior support
  constructor
  · dsimp only [posterior]
    rw [← Finset.sum_div]
    exact div_self support
  · have before := idHistoryMarginal w k normalized past (v :: future) distinct z
    have after := idHistoryMarginal w k normalized (past ++ [v]) future
      (by simpa using distinct) z
    simp only [List.append_assoc, List.singleton_append] at after
    rw [Expr.eval]
    rw [show (marginal (minus vs past) .joint).eval table z = mass from before]
    rw [show (marginal (minus vs (past ++ [v])) .joint).eval table z = _ from after]
    simp only [List.map_append, List.reverse_append, List.map_singleton,
      List.reverse_singleton, List.singleton_append, historyLikelihood, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [posterior, h]
    ring

/-- Summing out observed coordinates commutes with averaging the
complete-data table over a finite latent disturbance. Thus prefix-mass
identities can be checked separately at each disturbance realization. -/
theorem marginalLatentMixture {K H : Type*} [Fintype K] [Fintype H]
    (coords : List Nat) (weight : H → ℝ) (table : H → (Nat → K) → ℝ)
    (z : Nat → K) :
    sumCoordinates coords (fun a => ∑ h, weight h * table h a) z =
      ∑ h, weight h * sumCoordinates coords (table h) z := by
  induction coords generalizing z with
  | nil => rfl
  | cons i rest ih =>
    simp only [sumCoordinates, ih, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- The retained coordinates may be interleaved with the removed ones.
Within each hidden state, assume the table splits into a retained factor
and normalized sequential mechanisms for the removed variables conditional
on the retained values. Summing out the latter recovers the retained mixture. -/
theorem interleavedHistoryMarginal {K U : Type*} [Fintype K] [Fintype U]
    (kept gone : List Nat) (unique : gone.Nodup) (apart : kept.Disjoint gone)
    (weight : U → ℝ) (factor : U → List K → ℝ)
    (step : List K → U → List K → K → ℝ)
    (normalized : ∀ r u h, ∑ x, step r u h x = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ u, (weight u * factor u (kept.map a)) *
      historyLikelihood (step (kept.map a)) u (gone.map a).reverse) (z : Nat → K) :
    (marginal gone e).eval p z = ∑ u, weight u * factor u (kept.map z) := by
  let table := fun (r : List K) (a : Nat → K) => ∑ u, (weight u * factor u r) *
    historyLikelihood (step r) u (gone.map a).reverse
  have freeze (xs : List Nat) (disj : kept.Disjoint xs) (a : Nat → K) :
      sumCoordinates xs (fun b => table (kept.map b) b) a =
      sumCoordinates xs (table (kept.map a)) a := by
    induction xs generalizing a with
    | nil => rfl
    | cons i xs ih =>
      simp only [sumCoordinates]
      apply Finset.sum_congr rfl
      intro x _
      rw [ih (fun _ hk hg => disj hk (List.mem_cons_of_mem _ hg))]
      have fixed : kept.map (Function.update a i x) = kept.map a := by
        apply List.map_congr_left
        intro j hj
        exact Function.update_of_ne (fun eq => disj hj (by simp [eq])) _ _
      rw [fixed]
  rw [marginalEval, show e.eval p = (fun b => table (kept.map b) b) from funext model,
    freeze gone apart z]
  simpa [table, historyLikelihood] using jointHistoryPrefix
    (fun u => weight u * factor u (kept.map z)) (step (kept.map z))
    (normalized (kept.map z)) [] gone unique (by simp) z

/-- Eliminate normalized local mechanisms in topological order. Earlier
factors cannot depend on later values, and the retained product is invariant
under every eliminated coordinate update. No joint history factorization
for the eliminated variables needs to be supplied. -/
theorem orderedLocalMarginal {K : Type*} [Fintype K] (gone : List Nat)
    (ordered : gone.Pairwise (· < ·)) (factor : Nat → (Nat → K) → ℝ)
    (locality : ∀ i j, i < j → ∀ a x, factor i (Function.update a j x) = factor i a)
    (normalized : ∀ i ∈ gone, ∀ a, ∑ x, factor i (Function.update a i x) = 1)
    (retained : (Nat → K) → ℝ)
    (fixed : ∀ i ∈ gone, ∀ a x, retained (Function.update a i x) = retained a)
    (z : Nat → K) :
    sumCoordinates gone (fun a => retained a * (gone.map (fun i => factor i a)).prod) z =
      retained z := by
  induction gone generalizing retained z with
  | nil => simp [sumCoordinates]
  | cons i rest ih =>
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp ordered
    let head := fun a => retained a * factor i a
    have stable : ∀ j ∈ rest, ∀ a x, head (Function.update a j x) = head a := by
      intro j hj a x
      simp [head, fixed j (List.mem_cons_of_mem _ hj), locality i j (before j hj)]
    have elim := ih sorted (fun j hj => normalized j (List.mem_cons_of_mem _ hj)) head stable
    simp only [sumCoordinates, List.map_cons, List.prod_cons, ← mul_assoc]
    change (∑ x, sumCoordinates rest (fun a => head a * _) (Function.update z i x)) = _
    simp_rw [elim]
    simp only [head, fixed i (List.mem_cons_self ..)]
    rw [← Finset.mul_sum, normalized i (List.mem_cons_self ..), mul_one]

/-- A parent-closed retained set satisfies the invariance needed for
ordered elimination, directly from the dependency graph of the factors. -/
theorem parentClosedLocalMarginal {K : Type*} [Fintype K] (kept gone : List Nat)
    (apart : kept.Disjoint gone) (ordered : gone.Pairwise (· < ·))
    (parent : Nat → Nat → Prop) (earlier : ∀ j i, parent j i → j < i)
    (closed : ∀ i ∈ kept, ∀ j, parent j i → j ∈ kept)
    (factor : Nat → (Nat → K) → ℝ)
    (locality : ∀ i j, i ≠ j → ¬ parent j i → ∀ a x,
      factor i (Function.update a j x) = factor i a)
    (normalized : ∀ i ∈ gone, ∀ a, ∑ x, factor i (Function.update a i x) = 1)
    (z : Nat → K) :
    let product := fun (vs : List Nat) a => (vs.map (fun i => factor i a)).prod
    sumCoordinates gone (fun a => product kept a * product gone a) z = product kept z := by
  intro product
  apply orderedLocalMarginal gone ordered factor
    (fun i j hij => locality i j hij.ne (fun h => (Nat.lt_asymm hij (earlier j i h))))
    normalized (product kept)
  intro j hj a x
  dsimp [product]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact locality i j (fun eq => apart hi (eq ▸ hj))
    (fun h => apart (closed i hi j h) hj) a x

/-- Within a recursive table represented as a latent mixture of local
mechanisms, any ordered prefix marginal keeps exactly its own factors.
Vertex labels need not be contiguous or start at zero. -/
theorem localMixturePrefix {K U : Type*} [Fintype K] [Fintype U]
    (past future : List Nat) (order : (past ++ future).Pairwise (· < ·))
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i < j → ∀ a x, f u i (Function.update a j x) = f u i a)
    (norm : ∀ u i, i ∈ future → ∀ a, ∑ x, f u i (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (represented : ∀ a, e.eval p a =
      ∑ u, w u * ((past ++ future).map (fun i => f u i a)).prod) (z : Nat → K) :
    sumCoordinates future (e.eval p) z =
      ∑ u, w u * (past.map (fun i => f u i z)).prod := by
  rw [funext represented, marginalLatentMixture]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  simp only [List.map_append, List.prod_append]
  obtain ⟨_, sorted, before⟩ := List.pairwise_append.mp order
  apply orderedLocalMarginal future sorted (f u) (locality u) (norm u)
    (fun a => (past.map (fun i => f u i a)).prod)
  intro j hj a x
  congr 1
  apply List.map_congr_left
  intro i hi
  exact locality u i j (before i hi j hj) a x

/-- Factor the resulting local mixture across independent district
disturbances, preserving the inherited order and labels of the prefix. -/
theorem dependentDistrictProduct {D : Type*} {U : D → Type*} [Fintype D] [DecidableEq D] [∀ j, Fintype (U j)]
    (nodes : List Nat) (owner : Nat → D) (w : (j : D) → U j → ℝ) (k : (i : Nat) → U (owner i) → ℝ) :
    (∑ h : (j : D) → U j, (∏ d, w d (h d)) * (nodes.map (fun i => k i (h (owner i)))).prod) =
      ∏ d, ∑ u, w d u * (nodes.map (fun i => if eq : owner i = d then k i (eq.symm ▸ u) else 1)).prod := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.prod_mul_distrib]
  congr 1
  induction nodes with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.prod_cons, Finset.prod_mul_distrib, ← ih]
    simp

/-- Specialization to a common finite hidden state space. -/
theorem latentListDistrictProduct {D U : Type*} [Fintype D] [DecidableEq D] [Fintype U]
    (nodes : List Nat) (owner : Nat → D) (w : D → U → ℝ) (k : Nat → U → ℝ) :
    (∑ h : D → U, (∏ d, w d (h d)) * (nodes.map (fun i => k i (h (owner i)))).prod) =
      ∏ d, ∑ u, w d u * (nodes.map (fun i => if owner i = d then k i u else 1)).prod := by
  simpa using dependentDistrictProduct (U := fun _ => U) nodes owner w k

/-- In an inherited vertex order, multiplying just the updates owned by
one district recovers its final factor. The induction carries the already
processed prefix, so neither contiguous labels nor renumbering is needed. -/
theorem labeledDistrictChain {D : Type*} [DecidableEq D] (d : D) (owner : Nat → D)
    (factor : List Nat → D → ℝ) (before after : Nat → D → ℝ)
    (past rest : List Nat)
    (steps : ∀ left i right, rest = left ++ i :: right →
      before i = factor (past ++ left) ∧ after i = factor (past ++ left ++ [i]) ∧
      before i d ≠ 0 ∧ (owner i ≠ d → after i d = before i d)) :
    factor past d * ((rest.filter (fun i => owner i == d)).map
      (fun i => after i d / before i d)).prod = factor (past ++ rest) d := by
  induction rest generalizing past with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨hb, ha, nz, same⟩ := steps [] i tail rfl
    simp only [List.append_nil] at hb ha
    have rec := ih (past ++ [i]) (fun left j right eq => by
      simpa [List.append_assoc] using steps (i :: left) j right (by simp [eq]))
    by_cases owned : owner i = d
    · simp [owned] at rec ⊢
      rw [← rec, ← ha, ← hb]
      field_simp
    · simp [owned] at rec ⊢
      rw [← rec, ← ha, same owned, hb]

/-- Evaluate the district extraction expression ID actually emits. When
observed prefix masses factor across districts and only the owning factor
changes, every conditional ratio reduces to its own district update. -/
theorem kernelDistrictValue {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (vs selected : List Nat) (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K)
    (owner : Nat → D) (before after : Nat → D → ℝ)
    (prefixMass : ∀ v ∈ selected,
      let past := vs.takeWhile (· != v)
      sumCoordinates (minus vs past) (e.eval p) z = ∏ d, before v d)
    (extended : ∀ v ∈ selected,
      let past := vs.takeWhile (· != v)
      sumCoordinates (minus vs (past ++ [v])) (e.eval p) z = ∏ d, after v d)
    (locality : ∀ v ∈ selected, ∀ d, d ≠ owner v → after v d = before v d)
    (support : ∀ v ∈ selected, (∏ d, before v d) ≠ 0) :
    (kernel vs selected e).eval p z =
      (selected.map fun v => after v (owner v) / before v (owner v)).prod := by
  simp only [kernel, Expr.eval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply, Expr.eval, marginalEval]
  rw [extended v hv, prefixMass v hv]
  exact districtUpdate _ _ _ (locality v hv) (support v hv)

/-- The emitted extraction evaluates to the selected final factor for
any inherited order with distinct labels and supported prefix products. -/
theorem inheritedKernelValue {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (vs : List Nat) (distinct : vs.Nodup) (d : D) (owner : Nat → D)
    (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K) (factor : List Nat → D → ℝ)
    (initial : factor [] d = 1)
    (prefixValue : ∀ left right, vs = left ++ right →
      sumCoordinates (minus vs left) (e.eval p) z = ∏ j, factor left j)
    (unchanged : ∀ left i right, vs = left ++ i :: right →
      ∀ j, j ≠ owner i → factor (left ++ [i]) j = factor left j)
    (support : ∀ left i right, vs = left ++ i :: right → (∏ j, factor left j) ≠ 0) :
    (kernel vs (vs.filter (fun i => owner i == d)) e).eval p z = factor vs d := by
  let past := fun i => vs.takeWhile (· != i)
  let before := fun i => factor (past i)
  let after := fun i => factor (past i ++ [i])
  have atSplit (l : List Nat) (i : Nat) (r : List Nat) (eq : vs = l ++ i :: r) :
      past i = l := by
    have nd := eq ▸ distinct
    have fresh : i ∉ l := fun h => (List.nodup_append.mp nd).2.2 h (by simp)
    have all : l.takeWhile (· != i) = l := List.takeWhile_eq_self_iff.mpr
      (fun x hx => by simpa using (show x ≠ i from fun h => fresh (h ▸ hx)))
    simp [past, eq, List.takeWhile_append, all]
  have split (i) (hi : i ∈ vs.filter (fun i => owner i == d)) :
      ∃ r, vs = past i ++ i :: r := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem (List.mem_filter.mp hi).1
    exact ⟨r, atSplit l i r eq ▸ eq⟩
  rw [kernelDistrictValue vs _ e p z owner before after
    (fun i hi => (split i hi).elim fun _ eq => prefixValue _ _ eq)
    (fun i hi => (split i hi).elim fun r eq => prefixValue _ r (by simpa using eq))
    (fun i hi => (split i hi).elim fun _ eq => unchanged _ _ _ eq)
    (fun i hi => (split i hi).elim fun _ eq => support _ _ _ eq)]
  have chain := labeledDistrictChain d owner factor before after [] vs (by
    intro l i r eq
    have h := atSplit l i r eq
    simp only [before, after, h, List.nil_append]
    exact ⟨trivial,trivial,Finset.prod_ne_zero_iff.mp (support l i r eq) d (Finset.mem_univ _),
      fun ne => unchanged l i r eq d ne.symm⟩)
  rw [initial, one_mul, List.nil_append] at chain
  convert chain using 2
  apply List.map_congr_left
  intro i hi
  rw [show owner i = d from beq_iff_eq.mp (List.mem_filter.mp hi).2]

/-- A likelihood depending on one district can be integrated against the
original product law; every other normalized district sums out. -/
theorem districtExpectationLift {D : Type*} {U : D → Type*} [Fintype D]
    [DecidableEq D] [∀ j, Fintype (U j)] (d : D) (w : (j : D) → U j → ℝ)
    (weights : ∀ j, ∑ u, w j u = 1) (value : U d → ℝ) :
    (∑ h : (j : D) → U j, (∏ j, w j (h j))*value (h d)) = ∑ u, w d u * value u := by
  classical
  let term := fun (j : D) (u : U j) => w j u * (if eq : j = d then value (eq ▸ u) else 1)
  have localProd (h : (j : D) → U j) :
      (∏ j, term j (h j)) = (∏ j, w j (h j))*value (h d) := by
    unfold term
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single d] <;> simp_all
  simp_rw [← localProd]
  rw [← Fintype.prod_sum, Finset.prod_eq_single d]
  · simp [term]
  · intro j _ ne
    simp [term, ne, weights]
  · simp

/-- Derive the emitted kernel's value directly from its input local model.
Independence of district disturbances and normalization of local mechanisms
give all prefix factorizations, also for nonconsecutive inherited labels. -/
theorem dependentDistrictExtraction {K D : Type*} {U : D → Type*} [Fintype K] [Fintype D] [DecidableEq D]
    [∀ j, Fintype (U j)] (vs : List Nat) (order : vs.Pairwise (· < ·)) (d : D) (owner : Nat → D)
    (w : (j : D) → U j → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : (i : Nat) → U (owner i) → (Nat → K) → ℝ)
    (locality : ∀ i j, i < j → ∀ u a x, f i u (Function.update a j x) = f i u a)
    (norm : ∀ i ∈ vs, ∀ u a, ∑ x, f i u (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : (j : D) → U j, (∏ j, w j (h j)) *
      (vs.map (fun i => f i (h (owner i)) a)).prod)
    (z : Nat → K)
    (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0) :
    (kernel vs (vs.filter (fun i => owner i == d)) e).eval p z =
      ∑ u, w d u * (vs.map (fun i => if eq : owner i = d then f i (eq.symm ▸ u) z else 1)).prod := by
  let factor := fun (nodes : List Nat) (j : D) => ∑ u, w j u *
    (nodes.map (fun i => if eq : owner i = j then f i (eq.symm ▸ u) z else 1)).prod
  have distinct : vs.Nodup := order.imp (fun h => Nat.ne_of_lt h)
  have prefixValue (l r : List Nat) (eq : vs = l ++ r) :
      sumCoordinates (minus vs l) (e.eval p) z = ∏ j, factor l j := by
    have apart := (List.nodup_append.mp (eq ▸ distinct)).2.2
    have suffix : minus vs l = r := by
      simp only [minus, eq, List.filter_append]
      have empty : (l.filter fun i => !l.contains i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        simp [hi]
      rw [empty, List.nil_append]
      apply List.filter_eq_self.mpr
      intro i hi
      simp [show i ∉ l from fun hl => apart hl hi]
    rw [suffix]
    exact (localMixturePrefix l r (eq ▸ order) (fun h : (j : D) → U j => ∏ j, w j (h j))
      (fun h i => f i (h (owner i))) (fun h i j lt => locality i j lt _)
      (fun h i hi => norm i (eq ▸ List.mem_append_right l hi) _) e p
      (fun a => by simpa only [← eq] using model a) z).trans
      (dependentDistrictProduct l owner w (fun i u => f i u z))
  apply inheritedKernelValue vs distinct d owner e p z factor
  · simp [factor, weights]
  · exact prefixValue
  · intro l i r eq j other
    simp [factor, Ne.symm other]
  · intro l i r eq
    rw [← prefixValue l (i :: r) eq]
    exact support l i r eq

private theorem selectedMechanismProduct {D : Type*} {U : D → Type*} [DecidableEq D]
    (vs : List Nat) (owner : Nat → D) (d : D) (h : (j : D) → U j)
    (f : (i : Nat) → U (owner i) → ℝ) :
    (vs.map (fun i => if eq : owner i = d then f i (eq.symm ▸ h d) else 1)).prod =
      ((vs.filter (fun i => owner i == d)).map (fun i => f i (h (owner i)))).prod := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    by_cases eq : owner i = d
    · have same : (eq.symm ▸ h d) = h (owner i) := by cases eq; rfl
      simp [List.filter_cons, eq, ih, same]
    · simp [List.filter_cons, eq, ih]
/-- Evaluate the extracted district using the original joint disturbance law. -/
theorem districtExtractionJointLaw {K D : Type*} {U : D → Type*} [Fintype K] [Fintype D] [DecidableEq D]
    [∀ j, Fintype (U j)] (vs : List Nat) (order : vs.Pairwise (· < ·)) (d : D) (owner : Nat → D)
    (w : (j : D) → U j → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : (i : Nat) → U (owner i) → (Nat → K) → ℝ)
    (locality : ∀ i j, i < j → ∀ u a x, f i u (Function.update a j x) = f i u a)
    (norm : ∀ i ∈ vs, ∀ u a, ∑ x, f i u (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : (j : D) → U j, (∏ j, w j (h j)) *
      (vs.map (fun i => f i (h (owner i)) a)).prod)
    (z : Nat → K)
    (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0) :
    (kernel vs (vs.filter (fun i => owner i == d)) e).eval p z =
      ∑ h : (j : D) → U j, (∏ j, w j (h j)) *
        ((vs.filter (fun i => owner i == d)).map (fun i => f i (h (owner i)) z)).prod := by
  rw [dependentDistrictExtraction vs order d owner w weights f locality norm e p model z support]
  rw [← districtExpectationLift d w weights]
  apply Finset.sum_congr rfl
  intro h _
  rw [selectedMechanismProduct vs owner d h (fun i u => f i u z)]

/-- Specialization to a common finite hidden state space. -/
theorem modelDistrictExtraction {K D U : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    [Fintype U] (vs : List Nat) (order : vs.Pairwise (· < ·)) (d : D) (owner : Nat → D)
    (w : D → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → U → (Nat → K) → ℝ)
    (locality : ∀ i j, i < j → ∀ u a x, f i u (Function.update a j x) = f i u a)
    (norm : ∀ i ∈ vs, ∀ u a, ∑ x, f i u (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : D → U, (∏ j, w j (h j)) *
      (vs.map (fun i => f i (h (owner i)) a)).prod)
    (z : Nat → K)
    (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0) :
    (kernel vs (vs.filter (fun i => owner i == d)) e).eval p z =
      ∑ u, w d u * (vs.map (fun i => if owner i = d then f i u z else 1)).prod := by
  simpa using dependentDistrictExtraction (U := fun _ => U) vs order d owner w weights f locality norm e p model z support

/-- With vertices numbered in topological order, evaluate the actual
extraction expression all the way to the final district factor. -/
theorem extractedDistrictFactor {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (n : Nat) (d : D) (owner : Nat → D) (factor : Nat → D → ℝ)
    (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K)
    (initial : factor 0 d = 1)
    (locality : ∀ i < n, ∀ j, j ≠ owner i → factor (i+1) j = factor i j)
    (support : ∀ i < n, (∏ j, factor i j) ≠ 0)
    (prefixMass : ∀ v < n, let vs := List.range n; let past := vs.takeWhile (· != v)
      sumCoordinates (minus vs past) (e.eval p) z = ∏ j, factor v j)
    (extended : ∀ v < n, let vs := List.range n; let past := vs.takeWhile (· != v)
      sumCoordinates (minus vs (past ++ [v])) (e.eval p) z = ∏ j, factor (v+1) j) :
    (kernel (List.range n) ((List.range n).filter (fun v => owner v == d)) e).eval p z =
      factor n d := by
  let term := fun i => factor (i+1) (owner i) / factor i (owner i)
  have expand (m : Nat) :
      (((List.range m).filter (fun v => owner v == d)).map term).prod =
      ∏ i ∈ Finset.range m, if owner i = d then term i else 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.prod_append,
        Finset.prod_range_succ, ih]
      by_cases h : owner m = d <;> simp [h]
  have bound := fun v (hv : v ∈ (List.range n).filter (fun u => owner u == d)) =>
    List.mem_range.mp (List.mem_filter.mp hv).1
  rw [kernelDistrictValue _ _ e p z owner factor (fun i => factor (i+1))
    (fun v hv => prefixMass v (bound v hv)) (fun v hv => extended v (bound v hv))
    (fun v hv => locality v (bound v hv)) (fun v hv => support v (bound v hv))]
  rw [expand]
  rw [← districtChain owner factor n d initial locality support]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : owner i = d
  · simp only [if_pos h, term]
    exact (districtUpdate _ _ _ (locality i (Finset.mem_range.mp hi))
      (support i (Finset.mem_range.mp hi))).symm
  · simp [h]

/-- If the input prefix marginals agree with the finite latent mixture,
district extraction returns the selected local likelihoods averaged over
that district's own disturbance. Factorization and locality are derived. -/
theorem extractedLatentDistrict {K D U : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    [Fintype U] (n : Nat) (d : D) (owner : Nat → D) (w : D → U → ℝ)
    (k : Nat → U → ℝ) (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K)
    (normalized : ∀ j, ∑ h, w j h = 1) :
    let mass := fun t => ∑ h : D → U, (∏ j, w j (h j)) *
      ∏ i ∈ Finset.range t, k i (h (owner i))
    (∀ i < n, mass i ≠ 0) →
    (∀ i < n, let vs := List.range n; let past := vs.takeWhile (· != i)
      sumCoordinates (minus vs past) (e.eval p) z = mass i ∧
      sumCoordinates (minus vs (past ++ [i])) (e.eval p) z = mass (i+1)) →
    (kernel (List.range n) ((List.range n).filter (fun v => owner v == d)) e).eval p z =
      ∑ h, w d h * ∏ i ∈ Finset.range n, if owner i = d then k i h else 1 := by
  intro mass support observed
  apply extractedDistrictFactor n d owner (latentPrefix owner w k) e p z
  · simp [latentPrefix, normalized]
  · intro i _ j hj
    simp [latentPrefix, Finset.prod_range_succ, Ne.symm hj]
  · intro i hi
    rw [← latentJointPrefix]
    exact support i hi
  · intro i hi
    exact (observed i hi).1.trans (latentJointPrefix owner w k i)
  · intro i hi
    exact (observed i hi).2.trans (latentJointPrefix owner w k (i+1))

/-- Marginalizing in two stages, as when ID first discards nonancestors,
gives the same table as a single elimination of those coordinates. The
input may already be a kernel returned by another recursive call. -/
theorem stagedMarginal {K : Type*} [Fintype K] (first second all : List Nat)
    (disjointUnique : (second ++ first).Nodup) (order : (second ++ first).Perm all)
    (e : Expr) (p : (Nat → K) → ℝ) (z : Nat → K) :
    (marginal second (marginal first e)).eval p z = (marginal all e).eval p z := by
  simp only [marginalEval]
  have inner : (marginal first e).eval p = sumCoordinates first (e.eval p) :=
    funext (marginalEval first e p)
  rw [inner, ← sumCoordinatesPerm order disjointUnique]
  clear order disjointUnique
  induction second generalizing z with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, sumCoordinates]
    exact Finset.sum_congr rfl fun x _ => ih _

/-- At a fixed joint disturbance realization, structural equations depend
only on parents. Two interventions agreeing on a parent-closed set have
identical responses there, regardless of the assignments outside it. -/
theorem ancestralResponse {K : Type*} (parent : Nat → Nat → Prop)
    (earlier : ∀ j i, parent j i → j < i) (keep : Set Nat)
    (closed : ∀ i ∈ keep, ∀ j, parent j i → j ∈ keep)
    (mechanism : Nat → (Nat → K) → K)
    (locality : ∀ i x y, (∀ j, parent j i → x j = y j) → mechanism i x = mechanism i y)
    (a b : Nat → Option K) (agree : ∀ i ∈ keep, a i = b i)
    (x y : Nat → K)
    (solveX : ∀ i, x i = (a i).getD (mechanism i x))
    (solveY : ∀ i ∈ keep, y i = (b i).getD (mechanism i y)) :
    ∀ i ∈ keep, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have same := locality i x y (fun j hj => ih j (earlier j i hj) (closed i hi j hj))
    rw [solveX i, solveY i hi, agree i hi, same]

/-- Search soundness on the induced graph: each returned vertex reaches a
target along directed edges within the supplied vertex set. A target
reaches itself by a path of length zero. -/
private theorem closureSound (edge : Nat → Nat → Bool) (vs targets : List Nat)
    (inside : ∀ t ∈ targets, t ∈ vs) (v : Nat) (found : v ∈ closure vs targets edge) :
    ∃ t ∈ targets, Relation.ReflTransGen
      (fun i j => i ∈ vs ∧ j ∈ vs ∧ edge i j = true) v t := by
  let step := fun (seen : List Nat) => vs.filter fun i =>
    seen.contains i || seen.any (fun j => edge i j)
  have rounds (n : Nat) : ∀ i ∈ n.fold (fun _ _ => step) targets, i ∈ vs ∧
      ∃ t ∈ targets, Relation.ReflTransGen
        (fun i j => i ∈ vs ∧ j ∈ vs ∧ edge i j = true) i t := by
    induction n with
    | zero =>
      intro i hi
      exact ⟨inside i hi, i, hi, .refl⟩
    | succ n ih =>
      intro i hi
      rw [Nat.fold_succ] at hi
      simp only [step, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
        List.any_eq_true] at hi
      refine ⟨hi.1, ?_⟩
      rcases hi.2 with old | ⟨j, hj, edge⟩
      · exact (ih i old).2
      · obtain ⟨hjv,t,ht,path⟩ := ih j hj
        exact ⟨t, ht, path.head ⟨hi.1, hjv, edge⟩⟩
  exact (rounds vs.length v found).2

/-- With at least one target, every nonstationary round adds a vertex.
The finite round budget therefore suffices even if the graph has cycles. -/
private theorem closureComplete (edge : Nat → Nat → Bool) (vs targets : List Nat)
    (inside : ∀ t ∈ targets, t ∈ vs) {v t : Nat} (ht : t ∈ targets)
    (path : Relation.ReflTransGen
      (fun i j => i ∈ vs ∧ j ∈ vs ∧ edge i j = true) v t) :
    v ∈ closure vs targets edge := by
  let step := fun (seen : List Nat) => vs.filter fun i =>
    seen.contains i || seen.any (fun j => edge i j)
  let seen := fun n : Nat => n.fold (fun _ _ => step) targets
  have next (n i : Nat) : i ∈ seen (n+1) ↔
      i ∈ vs ∧ (i ∈ seen n ∨ ∃ j ∈ seen n, edge i j = true) := by
    simp [seen, Nat.fold_succ, step]
  have sub (n : Nat) : ∀ i ∈ seen n, i ∈ vs := by
    cases n with
    | zero => exact inside
    | succ n => exact fun i hi => ((next n i).mp hi).1
  have mono (n : Nat) : (seen n).toFinset ⊆ (seen (n+1)).toFinset := by
    simpa only [Finset.subset_iff, List.mem_toFinset] using
      (fun i (hi : i ∈ seen n) => (next n i).mpr ⟨sub n i hi, Or.inl hi⟩)
  let closed := fun n => ∀ i ∈ vs, ∀ j ∈ seen n, edge i j = true → i ∈ seen n
  have growth (n : Nat) : closed n ∨ n < (seen n).toFinset.card := by
    induction n with
    | zero => exact Or.inr (Finset.card_pos.mpr ⟨t, List.mem_toFinset.mpr ht⟩)
    | succ n ih =>
      by_cases h : closed n
      · left
        have back : ∀ i ∈ seen (n+1), i ∈ seen n := by
          intro i hi
          obtain ⟨hv, old | ⟨j,hj,e⟩⟩ := (next n i).mp hi
          · exact old
          · exact h i hv j hj e
        intro i hv j hj e
        exact (next n i).mpr ⟨hv, Or.inr ⟨j,back j hj,e⟩⟩
      · right
        have lt : (seen n).toFinset ⊂ (seen (n+1)).toFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨mono n, ?_⟩
          intro eq
          apply h
          intro i hv j hj e
          apply List.mem_toFinset.mp
          rw [eq]
          exact List.mem_toFinset.mpr ((next n i).mpr ⟨hv, Or.inr ⟨j,hj,e⟩⟩)
        exact Nat.lt_of_le_of_lt (ih.resolve_left h) (Finset.card_lt_card lt)
  have bound : (seen vs.length).toFinset.card ≤ vs.length :=
    (Finset.card_le_card (show (seen vs.length).toFinset ⊆ vs.toFinset by
      simpa only [Finset.subset_iff, List.mem_toFinset] using sub vs.length)).trans
        (List.toFinset_card_le vs)
  have done := (growth vs.length).resolve_right (Nat.not_lt.mpr bound)
  have retain (n : Nat) : t ∈ seen n := by
    induction n with
    | zero => exact ht
    | succ n ih => exact (next n t).mpr ⟨inside t ht, Or.inl ih⟩
  have backwards {a b : Nat} (p : Relation.ReflTransGen
      (fun i j => i ∈ vs ∧ j ∈ vs ∧ edge i j = true) a b) :
      b ∈ seen vs.length → a ∈ seen vs.length := by
    induction p with
    | refl => exact id
    | tail _ edge ih => exact fun hb => ih (done _ edge.1 _ hb edge.2.2)
  exact backwards path (retain vs.length)

theorem ancestorSearchSound (g : ADMG) (vs targets : List Nat)
    (inside : ∀ t ∈ targets, t ∈ vs) (v : Nat) (found : v ∈ ancestors g vs targets) :
    ∃ t ∈ targets, Relation.ReflTransGen
      (fun i j => i ∈ vs ∧ j ∈ vs ∧ (i,j) ∈ g.directed) v t := by
  simpa only [List.contains_iff_mem] using closureSound (fun i j => g.directed.contains (i,j)) vs targets inside v found

theorem ancestorSearchComplete (g : ADMG) (vs targets : List Nat)
    (inside : ∀ t ∈ targets, t ∈ vs) {v t : Nat} (ht : t ∈ targets)
    (path : Relation.ReflTransGen
      (fun i j => i ∈ vs ∧ j ∈ vs ∧ (i,j) ∈ g.directed) v t) :
    v ∈ ancestors g vs targets := by
  simpa only [List.contains_iff_mem] using closureComplete (fun i j => g.directed.contains (i,j)) vs targets inside ht (by simpa only [List.contains_iff_mem] using path)

/-- Summing out the nonancestors found by the actual search in a finite
mixture of local mechanisms leaves precisely the factors of the ancestors.
Vertices outside the current graph are held fixed. -/
theorem searchedAncestorMarginal {K U : Type*} [Fintype K] [Fintype U]
    (g : ADMG) (vs targets : List Nat) (inside : targets ⊆ vs)
    (sorted : vs.Pairwise (· < ·)) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i ≠ j → (j,i) ∉ g.directed → ∀ a x,
      f u i (Function.update a j x) = f u i a)
    (norm : ∀ u i, i ∈ vs → ∀ a, ∑ x, f u i (Function.update a i x) = 1)
    (z : Nat → K) :
    let anc := ancestors g vs targets
    let kept := vs.filter (fun i => decide (i ∈ anc))
    let gone := vs.filter (fun i => decide (i ∉ anc))
    let prod := fun u (nodes : List Nat) a => (nodes.map (fun i => f u i a)).prod
    sumCoordinates gone (fun a => ∑ u, w u * prod u vs a) z =
      ∑ u, w u * prod u kept z := by
  intro anc kept gone prod
  rw [marginalLatentMixture]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  have split (a : Nat → K) : prod u vs a = prod u kept a * prod u gone a :=
    (List.prod_map_filter_mul_prod_map_filter_not (fun i => i ∈ anc) (fun i => f u i a) vs).symm
  rw [show prod u vs = (fun a => prod u kept a * prod u gone a) from funext split]
  apply orderedLocalMarginal gone (sorted.filter _) (f u)
    (fun i j lt => locality u i j lt.ne (fun edge => (Nat.lt_asymm lt (earlier j i edge))))
    (fun i hi => norm u i (List.mem_filter.mp hi).1) (prod u kept)
  intro j hj a x
  obtain ⟨jvs, jnot⟩ := List.mem_filter.mp hj
  have outside : j ∉ anc := of_decide_eq_true jnot
  dsimp [prod]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨ivs, found⟩ := List.mem_filter.mp hi
  have ianc : i ∈ anc := of_decide_eq_true found
  obtain ⟨t, ht, path⟩ := ancestorSearchSound g vs targets (fun _ h => inside h) i ianc
  exact locality u i j (fun eq => outside (eq ▸ ianc)) (fun edge =>
    outside (ancestorSearchComplete g vs targets (fun _ h => inside h) ht
      (path.head ⟨jvs, ivs, edge⟩))) a x

theorem ancestorOrder (g : ADMG) (vs y : List Nat) (inside : y ⊆ vs) :
    vs.filter (fun i => decide (i ∈ ancestors g vs y)) = ancestors g vs y := by
  cases vs with
  | nil =>
    have empty : y = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i hi => by simpa using inside hi)
    subst y; rfl
  | cons v vs =>
    let edge := fun i j : Nat => g.directed.contains (i,j)
    let step := fun (seen : List Nat) => (v :: vs).filter fun i =>
      seen.contains i || seen.any (edge i)
    change (v :: vs).filter (fun i => decide (i ∈ (vs.length+1).fold (fun _ _ => step) y)) =
      (vs.length+1).fold (fun _ _ => step) y
    simp only [Nat.fold_succ, step]
    generalize (fun i => _ || _) = pred
    apply List.filter_congr
    intro i hi
    simp [hi]

/-- The actual marginal expression passed into the ancestor call represents
the primitive mixture restricted to the ordered ancestors. -/
theorem ancestorChildModel {K U : Type*} [Fintype K] [Fintype U]
    (g : ADMG) (vs y : List Nat) (inside : y ⊆ vs)
    (sorted : vs.Pairwise (· < ·)) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i ≠ j → (j,i) ∉ g.directed → ∀ a x,
      f u i (Function.update a j x) = f u i a)
    (norm : ∀ u i, i ∈ vs → ∀ a, ∑ x, f u i (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ u, w u * (vs.map (fun i => f u i a)).prod)
    (z : Nat → K) :
    (marginal (minus vs (ancestors g vs y)) e).eval p z =
      ∑ u, w u * ((ancestors g vs y).map (fun i => f u i z)).prod := by
  rw [marginalEval,show e.eval p = _ from funext model]
  have drop : minus vs (ancestors g vs y) = vs.filter (fun i => decide (i ∉ ancestors g vs y)) := by
    apply List.filter_congr
    intro i _
    simp
  rw [drop]
  simpa only [ancestorOrder g vs y inside] using
    searchedAncestorMarginal g vs y inside sorted earlier w f locality norm z

/-- Restricting both vertices and interventions to the original ancestors
preserves the outcome marginal. -/
theorem ancestorInterventionValue {K U : Type*} [Fintype K] [Fintype U]
    (g : ADMG) (vs y x : List Nat) (inside : y ⊆ minus vs x)
    (sorted : vs.Pairwise (· < ·)) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i ≠ j → (j,i) ∉ g.directed → ∀ a v,
      f u i (Function.update a j v) = f u i a)
    (norm : ∀ u i, i ∈ vs → ∀ a, ∑ v, f u i (Function.update a i v) = 1)
    (z : Nat → K) :
    let remaining := minus vs x
    let enlarged := minus (ancestors g vs y) (x.filter (ancestors g vs y).contains)
    let law := fun (nodes : List Nat) (a : Nat → K) =>
      ∑ u, w u * (nodes.map (fun i => f u i a)).prod
    sumCoordinates (minus enlarged y) (law enlarged) z =
      sumCoordinates (minus remaining y) (law remaining) z := by
  intro remaining enlarged law
  let extra := minus remaining (ancestors g vs y)
  let anc := ancestors g vs y
  have yvs : y ⊆ vs := fun _ hi => (List.mem_filter.mp (inside hi)).1
  have ordered : vs.filter (fun i => decide (i ∈ anc)) = anc := ancestorOrder g vs y yvs
  have kept : enlarged = remaining.filter (fun i => decide (i ∈ anc)) := by
    change (anc.filter (fun i => !(x.filter anc.contains).contains i)) = _
    conv_lhs => arg 2; rw [← ordered]
    change _ = (vs.filter (fun i => !x.contains i)).filter _
    simp only [List.filter_filter]
    apply List.filter_congr
    intro i hi
    by_cases hx : i ∈ x <;> by_cases ha : i ∈ anc <;> simp [hx,ha]
  have drop : extra = remaining.filter (fun i => decide (i ∉ anc)) := by
    apply List.filter_congr
    intro i _
    simp [extra,minus,anc]
  have noDup : remaining.Nodup := (sorted.imp (fun h => Nat.ne_of_lt h)).filter _
  have sub : y ⊆ anc := fun t ht => ancestorSearchComplete g vs y yvs ht .refl
  have nd : (minus enlarged y ++ extra).Nodup := by
    rw [List.nodup_append]
    refine ⟨(kept ▸ noDup.filter _).filter _, drop ▸ noDup.filter _, ?_⟩
    intro i hi hj
    rw [drop] at hj
    have mem := (List.mem_filter.mp hi).1
    rw [kept] at mem
    simp_all
  have perm : (minus enlarged y ++ extra).Perm (minus remaining y) := by
    apply (List.perm_ext_iff_of_nodup nd (noDup.filter _)).2
    intro i
    have implies := @sub i
    by_cases hy : i ∈ y <;> by_cases ha : i ∈ anc <;> simp_all [minus]
  have partialLaw : sumCoordinates extra (law remaining) = law enlarged := by
    funext a
    rw [drop, kept]
    let prod := fun u (nodes : List Nat) (a : Nat → K) => (nodes.map (fun i => f u i a)).prod
    let kept := remaining.filter (fun i => decide (i ∈ anc))
    let gone := remaining.filter (fun i => decide (i ∉ anc))
    change sumCoordinates gone (fun a => ∑ u, w u * prod u remaining a) a = ∑ u, w u * prod u kept a
    rw [marginalLatentMixture]
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    have split (a : Nat → K) : prod u remaining a = prod u kept a * prod u gone a :=
      (List.prod_map_filter_mul_prod_map_filter_not (fun i => i ∈ anc) (fun i => f u i a) remaining).symm
    rw [show prod u remaining = (fun a => prod u kept a * prod u gone a) from funext split]
    apply orderedLocalMarginal gone ((sorted.filter (fun i => !x.contains i)).filter _) (f u)
      (fun i j lt => locality u i j lt.ne (fun edge => (Nat.lt_asymm lt (earlier j i edge))))
      (fun i hi => norm u i (List.mem_filter.mp (List.mem_filter.mp hi).1).1) (prod u kept)
    intro j hj a x
    obtain ⟨jvs, jnot⟩ := List.mem_filter.mp hj
    have outside : j ∉ anc := of_decide_eq_true jnot
    dsimp [prod]
    congr 1
    apply List.map_congr_left
    intro i hi
    obtain ⟨ivs, found⟩ := List.mem_filter.mp hi
    have ianc : i ∈ anc := of_decide_eq_true found
    obtain ⟨t, ht, path⟩ := ancestorSearchSound g vs y yvs i ianc
    exact locality u i j (fun eq => outside (eq ▸ ianc)) (fun edge =>
      outside (ancestorSearchComplete g vs y yvs ht
        (path.head ⟨(List.mem_filter.mp jvs).1, (List.mem_filter.mp ivs).1, edge⟩))) a x
  rw [← partialLaw, ← sumCoordinatesPerm perm nd]
  generalize minus enlarged y = outer
  induction outer generalizing z with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, sumCoordinates]; exact Finset.sum_congr rfl fun _ _ => ih _

/-- Soundness of the executable ancestor branch given its child induction hypothesis. -/
theorem identifyAncestorStep {K U : Type*} [Fintype K] [Fintype U]
    (g : ADMG) (vs y x : List Nat) (inside : y ⊆ minus vs x)
    (sorted : vs.Pairwise (· < ·)) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i ≠ j → (j,i) ∉ g.directed → ∀ a v,
      f u i (Function.update a j v) = f u i a)
    (norm : ∀ u i, i ∈ vs → ∀ a, ∑ v, f u i (Function.update a i v) = 1)
    (fuel : Nat) (e out : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ u, w u * (vs.map (fun i => f u i a)).prod)
    (treated : x.isEmpty = false) (restrict : ancestors g vs y ≠ vs)
    (success : identify g (fuel+1) vs y x e = .ok out)
    (child : let an := ancestors g vs y
      ∀ q : Expr, (∀ a, q.eval p a = ∑ u, w u * (an.map (fun i => f u i a)).prod) →
        identify g fuel an y (x.filter an.contains) q = .ok out → ∀ a,
        let nodes := minus an (x.filter an.contains)
        out.eval p a = sumCoordinates (minus nodes y)
          (fun b => ∑ u, w u * (nodes.map (fun i => f u i b)).prod) a)
    (z : Nat → K) :
    out.eval p z = sumCoordinates (minus (minus vs x) y)
      (fun a => ∑ u, w u * ((minus vs x).map (fun i => f u i a)).prod) z := by
  have yvs : y ⊆ vs := fun _ hi => (List.mem_filter.mp (inside hi)).1
  simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr restrict] at success
  exact (child _ (ancestorChildModel g vs y yvs sorted earlier w f locality norm e p model)
    (by simpa using success) z).trans
    (ancestorInterventionValue g vs y x inside sorted earlier w f locality norm z)

theorem augmentInterventionValue {K U : Type*} [Fintype K] [Fintype U]
    (g : ADMG) (vs y x : List Nat) (inside : y ⊆ minus vs x)
    (sorted : vs.Pairwise (· < ·)) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i ≠ j → (j,i) ∉ g.directed → ∀ a v,
      f u i (Function.update a j v) = f u i a)
    (norm : ∀ u i, i ∈ vs → ∀ a, ∑ v, f u i (Function.update a i v) = 1)
    (z : Nat → K) :
    let remaining := minus vs x
    let extra := minus remaining (ancestors g remaining y)
    let enlarged := minus vs (x ++ extra)
    let law := fun (nodes : List Nat) (a : Nat → K) =>
      ∑ u, w u * (nodes.map (fun i => f u i a)).prod
    sumCoordinates (minus enlarged y) (law enlarged) z =
      sumCoordinates (minus remaining y) (law remaining) z := by
  intro remaining extra enlarged law
  let anc := ancestors g remaining y
  have kept : enlarged = remaining.filter (fun i => decide (i ∈ anc)) := by
    change vs.filter _ = (vs.filter (fun i => !x.contains i)).filter _
    rw [List.filter_filter]
    apply List.filter_congr
    intro i hi
    by_cases hx : i ∈ x <;> by_cases ha : i ∈ anc <;> simp_all [extra,anc,remaining,minus]
  have drop : extra = remaining.filter (fun i => decide (i ∉ anc)) := by
    apply List.filter_congr
    intro i _
    simp [extra,minus,anc]
  have noDup : remaining.Nodup := (sorted.imp (fun h => Nat.ne_of_lt h)).filter _
  have sub : y ⊆ anc := fun t ht => ancestorSearchComplete g remaining y inside ht .refl
  have nd : (minus enlarged y ++ extra).Nodup := by
    rw [List.nodup_append]
    refine ⟨(kept ▸ noDup.filter _).filter _, drop ▸ noDup.filter _, ?_⟩
    intro i hi hj
    rw [drop] at hj
    have mem := (List.mem_filter.mp hi).1
    rw [kept] at mem
    simp_all
  have perm : (minus enlarged y ++ extra).Perm (minus remaining y) := by
    apply (List.perm_ext_iff_of_nodup nd (noDup.filter _)).2
    intro i
    have implies := @sub i
    by_cases hy : i ∈ y <;> by_cases ha : i ∈ anc <;> simp_all [minus]
  have partialLaw : sumCoordinates extra (law remaining) = law enlarged := by
    funext a
    rw [drop, kept]
    exact searchedAncestorMarginal g remaining y inside (sorted.filter _) earlier w f locality
      (fun u i hi => norm u i (List.mem_filter.mp hi).1) a
  rw [← partialLaw, ← sumCoordinatesPerm perm nd]
  generalize minus enlarged y = outer
  induction outer generalizing z with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, sumCoordinates]; exact Finset.sum_congr rfl fun _ _ => ih _
theorem identifyAugmentStep {K U : Type*} [Fintype K] [Fintype U]
    (g : ADMG) (vs y x : List Nat) (inside : y ⊆ minus vs x)
    (sorted : vs.Pairwise (· < ·)) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (w : U → ℝ) (f : U → Nat → (Nat → K) → ℝ)
    (locality : ∀ u i j, i ≠ j → (j,i) ∉ g.directed → ∀ a v,
      f u i (Function.update a j v) = f u i a)
    (norm : ∀ u i, i ∈ vs → ∀ a, ∑ v, f u i (Function.update a i v) = 1)
    (fuel : Nat) (e out : Expr) (p : (Nat → K) → ℝ)
    (treated : x.isEmpty = false) (anc : ancestors g vs y = vs)
    (extra : List Nat) (found : extra = minus (minus vs x) (ancestors g (minus vs x) y))
    (augment : extra.isEmpty = false)
    (success : identify g (fuel+1) vs y x e = .ok out)
    (child : identify g fuel vs y (x ++ extra) e = .ok out → ∀ z,
      let nodes := minus vs (x ++ extra)
      out.eval p z = sumCoordinates (minus nodes y)
        (fun a => ∑ u, w u * (nodes.map (fun i => f u i a)).prod) z)
    (z : Nat → K) :
    out.eval p z = sumCoordinates (minus (minus vs x) y)
      (fun a => ∑ u, w u * ((minus vs x).map (fun i => f u i a)).prod) z := by
  subst extra
  simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, anc, bne_self_eq_false,
    augment, Bool.not_false, ↓reduceDIte] at success
  exact (child (by simpa using success) z).trans
    (augmentInterventionValue g vs y x inside sorted earlier w f locality norm z)

/-- The intervention-enlargement branch preserves target responses pointwise.
Outside the remaining graph parents already have fixed, common values.
Inside it only ancestors of the targets must keep their mechanisms. -/
theorem augmentResponse {K : Type*} (g : ADMG) (remaining targets : List Nat)
    (inside : ∀ t ∈ targets, t ∈ remaining)
    (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (mechanism : Nat → (Nat → K) → K)
    (locality : ∀ i x y, (∀ j, (j,i) ∈ g.directed → x j = y j) →
      mechanism i x = mechanism i y)
    (x y : Nat → K) (fixed : ∀ j ∉ remaining, x j = y j)
    (before : ∀ i ∈ remaining, x i = mechanism i x)
    (after : ∀ i ∈ ancestors g remaining targets, y i = mechanism i y) :
    ∀ t ∈ targets, x t = y t := by
  have same (i : Nat) : i ∈ remaining → i ∈ ancestors g remaining targets → x i = y i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi ha
      obtain ⟨t,ht,path⟩ := ancestorSearchSound g remaining targets inside i ha
      rw [before i hi, after i ha]
      apply locality
      intro j edge
      by_cases hj : j ∈ remaining
      · exact ih j (earlier j i edge) hj
          (ancestorSearchComplete g remaining targets inside ht (path.head ⟨hj,hi,edge⟩))
      · exact fixed j hj
  intro t ht
  exact same t (inside t ht) (ancestorSearchComplete g remaining targets inside ht .refl)

/-- Restrict the actual treatment list as in ID's ancestor branch.
Discarded vertices may resume their natural mechanisms in the second
solution. For fixed outside inputs and disturbances the targets agree. -/
theorem restrictedTreatmentResponse {K : Type*} (g : ADMG) (vs targets x : List Nat)
    (inside : targets ⊆ vs) (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (mechanism : Nat → (Nat → K) → K) (assigned : Nat → K)
    (locality : ∀ i a b, (∀ j, (j,i) ∈ g.directed → a j = b j) →
      mechanism i a = mechanism i b)
    (a b : Nat → K) (outside : ∀ j ∉ vs, a j = b j)
    (before : ∀ i ∈ vs, a i = if i ∈ x then assigned i else mechanism i a)
    (after : ∀ i ∈ ancestors g vs targets,
      b i = if i ∈ x.filter (ancestors g vs targets).contains then assigned i else mechanism i b) :
    targets.map a = targets.map b := by
  have same := augmentResponse g vs targets (fun _ h => inside h) earlier
    (fun i v => if i ∈ x then assigned i else mechanism i v)
    (fun i v w agree => by simp only; split <;> first | rfl | exact locality i v w agree)
    a b outside before (fun i hi => by simpa [List.mem_filter, hi] using after i hi)
  exact List.map_congr_left same

/-- Each district search from a vertex returns exactly its bidirected
component in the induced graph, including isolated singleton vertices. -/
theorem districtReachable (g : ADMG) (vs : List Nat) {a b : Nat} (ha : a ∈ vs) :
    let edge := fun i j => g.bidirected.contains (i,j) || g.bidirected.contains (j,i);
    b ∈ closure vs [a] edge ↔ Relation.ReflTransGen
      (fun i j => i ∈ vs ∧ j ∈ vs ∧ edge i j = true) b a := by
  intro edge
  have inside : ∀ t ∈ [a], t ∈ vs := by simpa using ha
  constructor
  · intro h
    obtain ⟨t, ht, path⟩ := closureSound edge vs [a] inside b h
    simpa [List.mem_singleton.mp ht] using path
  · intro path
    exact closureComplete edge vs [a] inside (List.mem_singleton_self a) path

private theorem eraseDupsMembership {α : Type*} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  have loop (as bs : List α) : x ∈ List.eraseDups.loop as bs ↔ x ∈ as ∨ x ∈ bs := by
    induction as generalizing bs with
    | nil => simp [List.eraseDups.loop]
    | cons a as ih =>
      cases h : bs.elem a with
      | false => simp only [List.eraseDups.loop, h, ih, List.mem_cons]; tauto
      | true =>
        have ha : a ∈ bs := List.contains_iff_mem.mp h
        simp only [List.eraseDups.loop, h, ih, List.mem_cons]
        constructor
        · tauto
        · rintro ((rfl | hx) | hx)
          · exact Or.inr ha
          · exact Or.inl hx
          · exact Or.inr hx
  simpa [List.eraseDups] using loop xs []

/-- Characterization of the actual district list, after duplicate
search results are removed. -/
theorem districtListMembership (g : ADMG) (vs s : List Nat) :
    s ∈ districts g vs ↔ ∃ a ∈ vs, s = closure vs [a]
      (fun i j => g.bidirected.contains (i,j) || g.bidirected.contains (j,i)) := by
  rw [districts, eraseDupsMembership, List.mem_map]
  simp only [eq_comm]

theorem districtCover (g : ADMG) (vs : List Nat) {a : Nat} (ha : a ∈ vs) :
    ∃ s ∈ districts g vs, a ∈ s := by
  refine ⟨_, (districtListMembership g vs _).2 ⟨a,ha,rfl⟩, ?_⟩
  exact (districtReachable g vs ha).2 .refl

theorem districtOverlap (g : ADMG) (vs s t : List Nat)
    (hs : s ∈ districts g vs) (ht : t ∈ districts g vs) {common : Nat}
    (cs : common ∈ s) (ct : common ∈ t) : ∀ x, x ∈ s ↔ x ∈ t := by
  obtain ⟨a, ha, rfl⟩ := (districtListMembership g vs _).1 hs
  obtain ⟨b, hb, rfl⟩ := (districtListMembership g vs _).1 ht
  let R := fun i j => i ∈ vs ∧ j ∈ vs ∧
    (g.bidirected.contains (i,j) || g.bidirected.contains (j,i)) = true
  have sym : Symmetric R := by
    intro i j h
    exact ⟨h.2.1, h.1, by simpa [Bool.or_comm] using h.2.2⟩
  have ca : Relation.ReflTransGen R common a := (districtReachable g vs ha).1 cs
  have cb : Relation.ReflTransGen R common b := (districtReachable g vs hb).1 ct
  intro x
  apply (districtReachable g vs ha).trans
  apply Iff.trans _ (districtReachable g vs hb).symm
  exact ⟨fun p => p.trans ((Relation.ReflTransGen.symmetric sym ca).trans cb),
    fun p => p.trans ((Relation.ReflTransGen.symmetric sym cb).trans ca)⟩

/-- The final closure pass is a filter of the supplied graph order. -/
theorem districtOrder (g : ADMG) (vs s : List Nat) (hs : s ∈ districts g vs) :
    s = vs.filter s.contains := by
  obtain ⟨a, ha, rfl⟩ := (districtListMembership g vs _).1 hs
  cases vs with
  | nil => simp at ha
  | cons v vs =>
    simp only [closure, List.length_cons, Nat.fold_succ]
    generalize (fun i => _ || _) = pred
    apply List.filter_congr
    intro i hi
    simp [hi]

/-- Every vertex belongs to exactly one district as an ordered list. -/
theorem uniqueDistrict (g : ADMG) (vs : List Nat) {a : Nat} (ha : a ∈ vs) :
    ∃! s, s ∈ districts g vs ∧ a ∈ s := by
  obtain ⟨s,hs,has⟩ := districtCover g vs ha
  refine ⟨s, ⟨hs,has⟩, ?_⟩
  rintro t ⟨ht,hat⟩
  calc
    t = vs.filter t.contains := districtOrder g vs t ht
    _ = vs.filter s.contains := by
      apply List.filter_congr
      intro i _
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_iff_mem] using districtOverlap g vs t s ht hs hat has i
    _ = s := (districtOrder g vs s hs).symm

/-- Label a retained vertex by the district found by graph search. -/
noncomputable def vertexDistrict (g : ADMG) (vs : List Nat) (i : Nat) :
    Option ↥(districts g vs).toFinset :=
  if hi : i ∈ vs then
    some ⟨(uniqueDistrict g vs hi).exists.choose,
      List.mem_toFinset.mpr (uniqueDistrict g vs hi).exists.choose_spec.1⟩
  else none

private theorem filterVertexDistrict (g : ADMG) (vs : List Nat)
    (s : ↥(districts g vs).toFinset) :
    vs.filter (fun i => decide (vertexDistrict g vs i = some s)) = s.val := by
  have hs := List.mem_toFinset.mp s.property
  conv_rhs => rw [districtOrder g vs s.val hs]
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.contains_iff_mem, vertexDistrict, dif_pos hi, Option.some.injEq]
  constructor
  · intro eq
    have same := congrArg Subtype.val eq
    exact same ▸ (uniqueDistrict g vs hi).exists.choose_spec.2
  · intro his
    exact Subtype.ext ((uniqueDistrict g vs hi).unique
      (uniqueDistrict g vs hi).exists.choose_spec ⟨hs,his⟩)

/-- The graph-selected ordered district can serve directly as the next model's vertex list. -/
theorem computedDistrictExtraction {K : Type*} [Fintype K]
    (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (d : ↥(districts g vs).toFinset) {U : Option ↥(districts g vs).toFinset → Type*}
    [∀ j, Fintype (U j)]
    (w : (j : Option ↥(districts g vs).toFinset) → U j → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : (i : Nat) → U (vertexDistrict g vs i) → (Nat → K) → ℝ)
    (locality : ∀ i j, i < j → ∀ u a x, f i u (Function.update a j x) = f i u a)
    (norm : ∀ i ∈ vs, ∀ u a, ∑ x, f i u (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : (j : Option ↥(districts g vs).toFinset) → U j, (∏ j, w j (h j)) *
      (vs.map (fun i => f i (h (vertexDistrict g vs i)) a)).prod)
    (z : Nat → K)
    (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0) :
    (kernel vs d.val e).eval p z =
      ∑ h : (j : Option ↥(districts g vs).toFinset) → U j, (∏ j, w j (h j)) *
        (d.val.map (fun i => f i (h (vertexDistrict g vs i)) z)).prod := by
  have h := districtExtractionJointLaw vs order (some d) (vertexDistrict g vs) w weights f locality norm e p model z support
  simpa only [← filterVertexDistrict g vs d] using h

/-- Every disturbance with a surviving child belongs to one computed
district if its distinct children are joined by bidirected edges. This
also covers an edge disturbance with just one surviving endpoint. -/
theorem survivingDisturbanceDistrict (g : ADMG) (vs : List Nat) (child : Nat → Prop)
    (shared : ∀ a b, child a → child b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (active : ∃ a ∈ vs, child a) :
    ∃! s, s ∈ districts g vs ∧ ∀ b ∈ vs, child b → b ∈ s := by
  obtain ⟨a,ha,ca⟩ := active
  let s := closure vs [a] (fun i j => g.bidirected.contains (i,j) || g.bidirected.contains (j,i))
  have hs : s ∈ districts g vs := (districtListMembership g vs s).2 ⟨a,ha,rfl⟩
  have member (b) (hb : b ∈ vs) (cb : child b) : b ∈ s := by
    apply (districtReachable g vs ha).2
    by_cases eq : b = a
    · exact eq ▸ Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      exact ⟨hb,ha,by simpa only [Bool.or_eq_true, List.contains_iff_mem] using shared b a cb ca eq⟩
  refine ⟨s, ⟨hs,member⟩, ?_⟩
  rintro t ⟨ht,all⟩
  exact (uniqueDistrict g vs ha).unique ⟨ht,all a ha ca⟩ ⟨hs,member a ha ca⟩

/-- Assign active disturbances to the computed districts, then restrict
each mechanism to its own district vector. Reconstructing unused coordinates
at any fixed state preserves every local probability and its normalization. -/
theorem computedDistrictMechanisms {H U K : Type*} [Fintype K]
    (g : ADMG) (vs : List Nat) (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (defaultState : U) (f : Nat → (H → U) → (Nat → K) → ℝ)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (normalized : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1) :
    ∃ owner : H → List Nat,
      ∀ i ∈ vs, ∀ s ∈ districts g vs, i ∈ s →
        (∀ j, child j i → owner j = s) ∧
        ∃ localRule : ({j : H // owner j = s} → U) → (Nat → K) → ℝ,
          (∀ h a, localRule (fun j => h j.val) a = f i h a) ∧
          ∀ state a, ∑ x, localRule state (Function.update a i x) = 1 := by
  classical
  let active := fun j => ∃ b ∈ vs, child j b
  let owner := fun j => if h : active j then
    (survivingDisturbanceDistrict g vs (child j) (shared j) h).exists.choose else []
  refine ⟨owner, ?_⟩
  intro i hi s hs his
  have owns (j) (hj : child j i) : owner j = s := by
    have act : active j := ⟨i,hi,hj⟩
    have spec := (survivingDisturbanceDistrict g vs (child j) (shared j) act).exists.choose_spec
    dsimp only [owner]
    rw [dif_pos act]
    exact (uniqueDistrict g vs hi).unique ⟨spec.1,spec.2 i hi hj⟩ ⟨hs,his⟩
  let extend := fun (state : {j : H // owner j = s} → U) (j : H) =>
    if h : owner j = s then state ⟨j,h⟩ else defaultState
  refine ⟨owns, fun state => f i (extend state), ?_, fun state a => normalized i hi _ a⟩
  intro h a
  apply depends i hi
  intro j hj
  simp [extend, owns j hj]

/-- Regroup independent primitive disturbances into district-specific
vectors without changing the mixture of any likelihood, pointwise in the
observed assignment. Empty groups contribute a single state of weight one. -/
theorem regroupDistrictDisturbances {H D U : Type*} [Fintype H] [Fintype D]
    [Fintype U] [DecidableEq H] [DecidableEq D] (owner : H → D)
    (w : H → U → ℝ) (likelihood : (H → U) → ℝ) :
    (∑ state : H → U, (∏ i, w i (state i)) * likelihood state) =
      ∑ grouped : (d : D) → {i : H // owner i = d} → U,
        (∏ d, ∏ i : {i : H // owner i = d}, w i.val (grouped d i)) *
        likelihood (fun i => grouped (owner i) ⟨i,rfl⟩) := by
  classical
  let pack : (H → U) ≃ ((d : D) → {i : H // owner i = d} → U) :=
    { toFun := fun state _ i => state i.val
      invFun := fun grouped i => grouped (owner i) ⟨i,rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun grouped => by
        funext d i
        rcases i with ⟨i,rfl⟩
        rfl }
  apply Fintype.sum_equiv pack
  intro state
  exact congrArg (fun weight => weight * likelihood state)
    (Fintype.prod_fiberwise owner (fun i => w i (state i))).symm

/-- The new district weight is normalized even if no disturbance was
assigned to this district. -/
theorem groupedDistrictWeightSum {H D U : Type*} [Fintype H] [Fintype U]
    [DecidableEq H] [DecidableEq D] (owner : H → D) (d : D)
    (w : H → U → ℝ) (norm : ∀ i, ∑ u, w i u = 1) :
    (∑ state : {i : H // owner i = d} → U,
      ∏ i : {i : H // owner i = d}, w i.val (state i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [norm]

/-- Regroup primitive disturbances in a product of vertex likelihoods. Each vertex
only reads the coordinates assigned to its district. -/
private theorem groupedVertexLikelihood {H D U : Type*} [Fintype H] [Fintype D] [Fintype U]
    [DecidableEq H] [DecidableEq D] (group : H → D) (owner : Nat → D)
    (vs : List Nat) (w : H → U → ℝ)
    (f : Nat → (H → U) → ℝ)
    (localRule : (i : Nat) → ({j : H // group j = owner i} → U) → ℝ)
    (agrees : ∀ i ∈ vs, ∀ state, localRule i (fun j => state j.val) = f i state) :
    (∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h)).prod) =
    ∑ h : (d : D) → {j : H // group j = d} → U,
      (∏ d, ∏ j : {j : H // group j = d}, w j.val (h d j)) *
      (vs.map (fun i => localRule i (h (owner i)))).prod := by
  rw [regroupDistrictDisturbances group w (fun state => (vs.map (fun i => f i state)).prod)]
  apply Finset.sum_congr rfl
  intro h _
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [← agrees i hi]
  congr 1
  funext j
  rcases j with ⟨j,hj⟩
  dsimp
  generalize owner i = d at hj ⊢
  subst d
  rfl

/-- Given district-local representations of the primitive mechanisms, extraction
preserves the original primitive disturbance distribution. -/
theorem primitiveDistrictExtraction {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (d : ↥(districts g vs).toFinset) (group : H → Option ↥(districts g vs).toFinset)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (localRule : (i : Nat) → ({j : H // group j = vertexDistrict g vs i} → U) → (Nat → K) → ℝ)
    (agrees : ∀ i ∈ vs, ∀ h a, localRule i (fun j => h j.val) a = f i h a)
    (locality : ∀ i j, i < j → ∀ u a x, localRule i u (Function.update a j x) = localRule i u a)
    (norm : ∀ i ∈ vs, ∀ u a, ∑ x, localRule i u (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (z : Nat → K) (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0) :
    (kernel vs d.val e).eval p z =
      ∑ h : H → U, (∏ j, w j (h j)) * (d.val.map (fun i => f i h z)).prod := by
  have subset : d.val ⊆ vs := by
    have eq := districtOrder g vs d.val (List.mem_toFinset.mp d.property)
    intro i hi
    rw [eq] at hi
    exact (List.mem_filter.mp hi).1
  rw [groupedVertexLikelihood group (vertexDistrict g vs) d.val w (fun i h => f i h z)
    (fun i u => localRule i u z) (fun i hi h => agrees i (subset hi) h z)]
  apply computedDistrictExtraction g vs order d _ (fun j => groupedDistrictWeightSum group j w weights)
    localRule locality norm e p _ z support
  intro a
  rw [model a]
  exact groupedVertexLikelihood group (vertexDistrict g vs) vs w (fun i h => f i h a) (fun i u => localRule i u a) (fun i hi h => agrees i hi h a)

/-- Construct district-local mechanisms from the graphical restriction on shared
hidden causes, then evaluate the extracted kernel in the primitive model. -/
theorem graphModelDistrictExtraction {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (d : ↥(districts g vs).toFinset) (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (locality : ∀ i j, i < j → ∀ h a x, f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (z : Nat → K) (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0) :
    (kernel vs d.val e).eval p z =
      ∑ h : H → U, (∏ j, w j (h j)) * (d.val.map (fun i => f i h z)).prod := by
  classical
  let active := fun j => ∃ i ∈ vs, child j i
  let group : H → Option ↥(districts g vs).toFinset := fun j =>
    if hj : active j then
      let witness := (survivingDisturbanceDistrict g vs _ (shared j) hj).exists
      some ⟨witness.choose, List.mem_toFinset.mpr witness.choose_spec.1⟩
    else none
  have owns (i) (hi : i ∈ vs) (j) (hj : child j i) : group j = vertexDistrict g vs i := by
    have act : active j := ⟨i,hi,hj⟩
    simp only [group, dif_pos act, vertexDistrict, dif_pos hi, Option.some.injEq]
    apply Subtype.ext
    have spec := (survivingDisturbanceDistrict g vs _ (shared j) act).exists.choose_spec
    exact (uniqueDistrict g vs hi).unique ⟨spec.1,spec.2 i hi hj⟩ (uniqueDistrict g vs hi).exists.choose_spec
  let extend (i : Nat) (u : {j : H // group j = vertexDistrict g vs i} → U) (j : H) :=
    if hj : group j = vertexDistrict g vs i then u ⟨j,hj⟩ else defaultState
  apply primitiveDistrictExtraction g vs order d group w weights f (fun i u => f i (extend i u))
    _ (fun i j hij u => locality i j hij _) (fun i hi u => norm i hi _) e p model z support
  intro i hi h a
  apply depends i hi
  intro j hj
  simp [extend, owns i hi j hj]

private theorem positiveMarginals {K : Type*} [Fintype K] (p : (Nat → K) → ℝ)
    (pos : ∀ a, 0 < p a) (xs : List Nat) (a : Nat → K) : 0 < sumCoordinates xs p a := by
  letI : Nonempty K := ⟨a 0⟩
  induction xs generalizing a with
  | nil => exact pos a
  | cons i tail ih => exact Finset.sum_pos (fun v _ => ih (Function.update a i v)) Finset.univ_nonempty

/-- Full observed support survives deletion of any subset of nonnegative
mechanisms, even when individual latent states have structural zeros. -/
theorem retainedModelSupport {K H : Type*} [Fintype K] [Fintype H]
    (vs nodes : List Nat) (sub : nodes ⊆ vs) (w : H → ℝ) (weights : ∀ h, 0 ≤ w h)
    (f : H → Nat → (Nat → K) → ℝ) (nonneg : ∀ h i, i ∈ vs → ∀ a, 0 ≤ f h i a)
    (overlap : ∀ a, 0 < ∑ h, w h * (vs.map (fun i => f h i a)).prod)
    (xs : List Nat) (a : Nat → K) :
    0 < sumCoordinates xs (fun z => ∑ h, w h * (nodes.map (fun i => f h i z)).prod) a := by
  apply positiveMarginals
  intro z
  have productNonneg (h) (l : List Nat) (hl : l ⊆ vs) :
      0 ≤ (l.map (fun i => f h i z)).prod := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact nonneg h i (hl hi) z
  have witness : ∃ h : H, 0 < w h * (vs.map (fun i => f h i z)).prod := by
    by_contra! absent
    exact (not_le_of_gt (overlap z)) (Finset.sum_nonpos fun h _ => absent h)
  obtain ⟨h,hh⟩ := witness
  have hw : 0 < w h := lt_of_le_of_ne (weights h) (by intro eq; simp [← eq] at hh)
  have allPos : ∀ i ∈ vs, 0 < f h i z := by
    intro i hi
    apply lt_of_le_of_ne (nonneg h i hi z)
    intro eq
    have zero : (0 : ℝ) ∈ vs.map (fun j => f h j z) := List.mem_map.mpr ⟨i,hi,eq.symm⟩
    simp [List.prod_eq_zero zero] at hh
  apply Finset.sum_pos' (fun v _ => mul_nonneg (weights v) (productNonneg v nodes sub))
  refine ⟨h,Finset.mem_univ _,mul_pos hw (List.prod_pos ?_)⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact allPos i (sub hi)

/-- Derive all conditioning support for a retained district from the original
observed mixture. -/
theorem supportedDistrictExtraction {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (d : ↥(districts g vs).toFinset) (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (locality : ∀ i j, i < j → ∀ h a x, f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (original : List Nat) (sub : vs ⊆ original)
    (nonnegW : ∀ j u, 0 ≤ w j u) (nonnegF : ∀ i ∈ original, ∀ h a, 0 ≤ f i h a)
    (overlap : ∀ a, 0 < ∑ h : H → U, (∏ j, w j (h j)) * (original.map (fun i => f i h a)).prod)
    (z : Nat → K) :
    (kernel vs d.val e).eval p z =
      ∑ h : H → U, (∏ j, w j (h j)) * (d.val.map (fun i => f i h z)).prod := by
  apply graphModelDistrictExtraction g vs order d defaultState w weights f child shared depends
    locality norm e p model z
  intro left i right _
  rw [show e.eval p = _ from funext model]
  exact (retainedModelSupport original vs sub (fun h => ∏ j, w j (h j))
    (fun h => Finset.prod_nonneg (fun j _ => nonnegW j (h j))) (fun h i a => f i h a)
    (fun h i hi a => nonnegF i hi h a) overlap _ z).ne'

/-- Soundness of the executable terminal branch when the untreated vertices
form a district of the current graph. -/
theorem identifyDistrictTerminal {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (y x : List Nat) (fuel : Nat) (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (locality : ∀ i j, i < j → ∀ h a x, f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (support : ∀ z left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0)
    (treated : x.isEmpty = false) (anc : ancestors g vs y = vs)
    (aug : (minus (minus vs x) (ancestors g (minus vs x) y)).isEmpty = true)
    (single : (districts g (minus vs x)).length ≤ 1)
    (proper : districts g vs ≠ [vs]) (district : minus vs x ∈ districts g vs)
    (z : Nat → K) :
    (identify g (fuel+1) vs y x e).toOption.map (fun t => t.eval p z) =
      some (sumCoordinates (minus (minus vs x) y)
        (fun a => ∑ h : H → U, (∏ j, w j (h j)) *
          ((minus vs x).map (fun i => f i h a)).prod) z) := by
  have chosen : (districts g vs).contains (minus vs x) := List.contains_iff_mem.mpr district
  simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, anc, bne_self_eq_false,
    aug, Bool.not_true, Nat.not_lt.mpr single, beq_eq_false_iff_ne.mpr proper, chosen,
    ↓reduceDIte, Except.toOption, Option.map, marginalEval]
  change some ((marginal (minus (minus vs x) y) (kernel vs (minus vs x) e)).eval p z) = _
  rw [marginalEval]
  apply congrArg some
  apply congrArg (fun k => sumCoordinates (minus (minus vs x) y) k z)
  funext a
  exact graphModelDistrictExtraction g vs order ⟨_,List.mem_toFinset.mpr district⟩
    defaultState w weights f child shared depends locality norm e p model a (support a)

private theorem districtChildUntreated (g : ADMG) (vs x t : List Nat)
    (lookup : (districts g vs).find? (fun s => (minus vs x).all s.contains) = some t) :
    minus t (x.filter t.contains) = minus vs x := by
  have ht := List.mem_of_find?_eq_some lookup
  have sub : minus vs x ⊆ t := by
    have a := List.find?_some (p := fun s : List Nat => (minus vs x).all s.contains) lookup
    simpa only [List.all_eq_true, List.contains_iff_mem] using a
  unfold minus
  conv_lhs => arg 2; rw [districtOrder g vs t ht]
  rw [List.filter_filter]
  apply List.filter_congr
  intro i hi
  by_cases hx : i ∈ x
  · by_cases hit : i ∈ t <;> simp [hx,hit]
  · have hit : i ∈ t := sub (by simp [minus, hi, hx])
    simp [hx, hit]

/-- If the recursive call on the containing district is sound for represented
kernels, the parent call returns the primitive intervention marginal. -/
theorem identifyDistrictChildStep {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (y x t : List Nat) (fuel : Nat) (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (locality : ∀ i j, i < j → ∀ h a x, f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (e : Expr) (p : (Nat → K) → ℝ)
    (model : ∀ a, e.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (support : ∀ z left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) (e.eval p) z ≠ 0)
    (treated : x.isEmpty = false) (anc : ancestors g vs y = vs)
    (aug : (minus (minus vs x) (ancestors g (minus vs x) y)).isEmpty = true)
    (single : (districts g (minus vs x)).length ≤ 1)
    (proper : districts g vs ≠ [vs]) (recurse : minus vs x ∉ districts g vs)
    (lookup : (districts g vs).find? (fun s => (minus vs x).all s.contains) = some t)
    (childCorrect : ∀ q : Expr, (∀ a, q.eval p a = ∑ h : H → U,
        (∏ j, w j (h j)) * (t.map (fun i => f i h a)).prod) →
      ∀ out, identify g fuel t y (x.filter t.contains) q = .ok out → ∀ a,
      out.eval p a = sumCoordinates (minus (minus t (x.filter t.contains)) y)
        (fun b => ∑ h : H → U, (∏ j, w j (h j)) *
          ((minus t (x.filter t.contains)).map (fun i => f i h b)).prod) a)
    (out : Expr) (success : identify g (fuel+1) vs y x e = .ok out) (z : Nat → K) :
    out.eval p z = sumCoordinates (minus (minus vs x) y)
      (fun a => ∑ h : H → U, (∏ j, w j (h j)) *
        ((minus vs x).map (fun i => f i h a)).prod) z := by
  have absent : (districts g vs).contains (minus vs x) = false := by simpa using recurse
  simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, anc, bne_self_eq_false,
    aug, Bool.not_true, Nat.not_lt.mpr single, beq_eq_false_iff_ne.mpr proper, absent,
    lookup, ↓reduceDIte] at success
  have call : identify g fuel t y (x.filter t.contains) (kernel vs t e) = .ok out := by
    simpa using success
  have modelChild (a) := graphModelDistrictExtraction g vs order
    ⟨t,List.mem_toFinset.mpr (List.mem_of_find?_eq_some lookup)⟩ defaultState w weights f
    child shared depends locality norm e p model a (support a)
  simpa only [districtChildUntreated g vs x t lookup] using childCorrect _ modelChild out call z

/-- Deleting vertices can split a bidirected district. Every resulting
district is contained in exactly one original district. -/
theorem districtRestriction (g : ADMG) (small big s : List Nat) (sub : small ⊆ big)
    (hs : s ∈ districts g small) :
    ∃! t, t ∈ districts g big ∧ s ⊆ t := by
  obtain ⟨a,ha,rfl⟩ := (districtListMembership g small s).1 hs
  let edge := fun i j => g.bidirected.contains (i,j) || g.bidirected.contains (j,i)
  let t := closure big [a] edge
  have atSmall := (districtReachable g small ha (b := a)).2 .refl
  have atBig := (districtReachable g big (sub ha) (b := a)).2 .refl
  have ht : t ∈ districts g big := (districtListMembership g big t).2 ⟨a,sub ha,rfl⟩
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · intro x hx
    have path := (districtReachable g small ha).1 hx
    apply (districtReachable g big (sub ha)).2
    clear hx ht atSmall atBig t hs ha
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ⟨sub e.1, sub e.2.1, e.2.2⟩
  · intro other ho
    exact (uniqueDistrict g big (sub ha)).unique ⟨ho.1,ho.2 atSmall⟩ ⟨ht,atBig⟩

/-- In ID's single-district branch, a nonempty remaining graph is
itself the sole district in the exact list representation. -/
theorem soleDistrict (g : ADMG) (vs : List Nat) (nonempty : vs ≠ [])
    (single : (districts g vs).length ≤ 1) : districts g vs = [vs] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil vs nonempty
  obtain ⟨s,hs,_⟩ := districtCover g vs ha
  have eq : districts g vs = [s] := by
    cases h : districts g vs with
    | nil => simp [h] at hs
    | cons t ts =>
      cases ts with
      | nil => simp [h] at hs; simp [hs]
      | cons u us => simp [h] at single
  have all : ∀ i ∈ vs, i ∈ s := by
    intro i hi
    obtain ⟨t,ht,hit⟩ := districtCover g vs hi
    rw [eq, List.mem_singleton] at ht
    exact ht ▸ hit
  have same := districtOrder g vs s hs
  rw [List.filter_eq_self.mpr (by simpa using all)] at same
  simpa [same] using eq

/-- The lookup that would raise missingDistrict always succeeds in the
nonempty single-district branch, and returns its unique container. -/
theorem lookupDistrict (g : ADMG) (small big : List Nat) (sub : small ⊆ big)
    (nonempty : small ≠ []) (single : (districts g small).length ≤ 1) :
    ∃ t, (districts g big).find? (fun t => small.all t.contains) = some t ∧
      ∀ u ∈ districts g big, small ⊆ u ↔ u = t := by
  have hs : small ∈ districts g small := by simp [soleDistrict g small nonempty single]
  obtain ⟨t, ht, unique⟩ := districtRestriction g small big small sub hs
  have accepts (s : List Nat) : small.all s.contains = true ↔ small ⊆ s := by
    simp only [List.all_eq_true, List.contains_iff_mem]
    rfl
  refine ⟨t, ?_, ?_⟩
  · cases h : (districts g big).find? (fun s => small.all s.contains) with
    | none => exact False.elim ((List.find?_eq_none.mp h t ht.1) ((accepts t).2 ht.2))
    | some u =>
      rw [unique u ⟨List.mem_of_find?_eq_some h, (accepts u).1 (List.find?_some (p := fun s : List Nat => small.all s.contains) h)⟩]
  · intro u hu
    exact ⟨fun h => unique u ⟨hu,h⟩, fun h => h ▸ ht.2⟩

/-- In the final recursive call of ID, the selected district adds at least
one intervened vertex to the remaining vertices. -/
theorem lookupAddsIntervention (g : ADMG) (vs x t : List Nat)
    (lookup : (districts g vs).find? (fun s => (minus vs x).all s.contains) = some t)
    (recurse : minus vs x ∉ districts g vs) : ∃ v ∈ t, v ∈ x := by
  classical
  by_contra! disjoint
  have ht := List.mem_of_find?_eq_some lookup
  have sub := List.find?_some (p := fun s : List Nat => (minus vs x).all s.contains) lookup
  rw [List.all_eq_true] at sub
  apply recurse
  have eq : minus vs x = t := by
    conv_rhs => rw [districtOrder g vs t ht]
    apply List.filter_congr
    intro v hv
    apply Bool.eq_iff_iff.mpr
    simp
    exact ⟨fun hx => List.contains_iff_mem.mp (sub v (List.mem_filter.mpr ⟨hv, by simpa using hx⟩)), disjoint v⟩
  exact eq ▸ ht

private theorem districtsNodup (g : ADMG) (vs : List Nat) : (districts g vs).Nodup := by
  have loop (xs seen : List (List Nat)) (h : seen.Nodup) :
      (List.eraseDups.loop xs seen).Nodup := by
    induction xs generalizing seen with
    | nil => simpa [List.eraseDups.loop] using h
    | cons a xs ih =>
      cases test : seen.elem a with
      | true => simpa only [List.eraseDups.loop, test] using ih seen h
      | false =>
        have fresh : a ∉ seen := by simpa using test
        simpa only [List.eraseDups.loop, test] using ih (a :: seen) (List.nodup_cons.mpr ⟨fresh,h⟩)
  exact loop _ [] (by simp)

private theorem districtPartition (g : ADMG) (vs : List Nat) (nd : vs.Nodup) :
    (districts g vs).flatten.Perm vs := by
  have subset (s) (hs : s ∈ districts g vs) : s ⊆ vs := by
    intro i hi
    rw [districtOrder g vs s hs] at hi
    exact (List.mem_filter.mp hi).1
  have flat : (districts g vs).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_,?_⟩
    · intro s hs
      rw [districtOrder g vs s hs]
      exact nd.filter _
    · apply (districtsNodup g vs).imp_of_mem
      intro s t hs ht ne i his hit
      exact ne ((uniqueDistrict g vs (subset s hs his)).unique ⟨hs,his⟩ ⟨ht,hit⟩)
  apply (List.perm_ext_iff_of_nodup flat nd).2
  intro i
  rw [List.mem_flatten]
  exact ⟨fun ⟨s,hs,hi⟩ => subset s hs hi, districtCover g vs⟩

private theorem partitionKernelProduct {K : Type*} [Fintype K] (g : ADMG) (vs : List Nat)
    (nd : vs.Nodup) (e : Expr) (p : (Nat → K) → ℝ) (a : Nat → K) :
    ((districts g vs).map (fun s => (kernel vs s e).eval p a)).prod =
      (kernel vs vs e).eval p a := by
  let term := fun v => ((kernel vs [v] e).eval p a)
  have value (s : List Nat) : (kernel vs s e).eval p a = (s.map term).prod := by
    simp [kernel, Expr.eval, term, List.map_map, Function.comp_def]
  simp_rw [value]
  have collapse (ss : List (List Nat)) :
      (ss.map (fun s => (s.map term).prod)).prod = (ss.flatten.map term).prod := by
    induction ss with
    | nil => rfl
    | cons s rest ih => simp [ih]
  rw [collapse]
  exact ((districtPartition g vs nd).map term).prod_eq

private theorem allMechanismsKernel {K U : Type*} [Fintype K] [Fintype U]
    (vs : List Nat) (order : vs.Pairwise (· < ·)) (w : U → ℝ) (weights : ∑ u, w u = 1)
    (f : Nat → U → (Nat → K) → ℝ)
    (locality : ∀ i j, i < j → ∀ u a x, f i u (Function.update a j x) = f i u a)
    (norm : ∀ i ∈ vs, ∀ u a, ∑ x, f i u (Function.update a i x) = 1)
    (p : (Nat → K) → ℝ) (model : ∀ a, p a = ∑ u, w u * (vs.map (fun i => f i u a)).prod)
    (z : Nat → K) (support : ∀ left i right, vs = left ++ i :: right →
      sumCoordinates (minus vs left) p z ≠ 0) :
    (kernel vs vs .joint).eval p z = p z := by
  have grouped (a) : Expr.eval p .joint a = ∑ h : Unit → U,
      (∏ j, w (h j)) * (vs.map (fun i => f i (h ()) a)).prod := by
    rw [Expr.eval,model]
    symm
    apply Fintype.sum_equiv (Equiv.funUnique Unit U) _ _
    intro h
    simp [Equiv.funUnique]
  have t := modelDistrictExtraction vs order () (fun _ => ()) (fun _ => w) (fun _ => weights)
    f locality norm .joint p grouped z (by rw [show Expr.eval p .joint = p from funext (fun _ => by rw [Expr.eval])]; exact support)
  simpa [model z] using t

/-- Product over the actual graph-search districts of primitive intervention
kernels, for a positive finite retained mixture. -/
theorem graphDistrictFactorization {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs : List Nat) (order : vs.Pairwise (· < ·))
    (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (locality : ∀ i j, i < j → ∀ h a x, f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (nonnegW : ∀ j u, 0 ≤ w j u) (nonnegF : ∀ i ∈ vs, ∀ h a, 0 ≤ f i h a)
    (overlap : ∀ a, 0 < ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (z : Nat → K) :
    let law := fun (nodes : List Nat) (a : Nat → K) =>
      ∑ h : H → U, (∏ j, w j (h j)) * (nodes.map (fun i => f i h a)).prod
    ((districts g vs).map (fun s => law s z)).prod = law vs z := by
  intro law
  let p := law vs
  have model (a) : Expr.eval p .joint a = p a := by rw [Expr.eval]
  have extract (s) (hs : s ∈ districts g vs) : law s z = (kernel vs s .joint).eval p z :=
    (supportedDistrictExtraction g vs order ⟨s,List.mem_toFinset.mpr hs⟩ defaultState w weights f
      child shared depends locality norm .joint p model vs (fun _ h => h) nonnegW nonnegF overlap z).symm
  rw [List.map_congr_left extract, partitionKernelProduct g vs (order.imp (fun h => Nat.ne_of_lt h))]
  apply allMechanismsKernel vs order (fun h : H → U => ∏ j, w j (h j)) _ f locality norm p
    (fun _ => rfl) z
  · intro left i right _
    exact (retainedModelSupport vs vs (fun _ h => h) _ (fun h => Finset.prod_nonneg
      (fun j _ => nonnegW j (h j))) (fun h i => f i h) (fun h i hi => nonnegF i hi h)
      overlap _ z).ne'
  · change (∑ h : H → U, ∏ j, w j (h j)) = 1
    rw [← Fintype.prod_sum]
    simp [weights]

/-- Combine successful ID calls on the computed districts under their induction hypotheses. -/
theorem identifySplitStep {K H U : Type*} [Fintype K] [Fintype H] [Fintype U]
    [DecidableEq H] (g : ADMG) (vs y x : List Nat) (order : vs.Pairwise (· < ·))
    (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (locality : ∀ i j, i < j → ∀ h a x, f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ vs, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (nonnegW : ∀ j u, 0 ≤ w j u) (nonnegF : ∀ i ∈ vs, ∀ h a, 0 ≤ f i h a)
    (overlap : ∀ a, 0 < ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (fuel : Nat) (e out : Expr) (p : (Nat → K) → ℝ)
    (treated : x.isEmpty = false) (anc : ancestors g vs y = vs)
    (aug : (minus (minus vs x) (ancestors g (minus vs x) y)).isEmpty = true)
    (split : 1 < (districts g (minus vs x)).length)
    (success : identify g (fuel+1) vs y x e = .ok out)
    (childCorrect : ∀ s ∈ districts g (minus vs x), ∀ q,
      identify g fuel vs s (minus vs s) e = .ok q → ∀ a,
      q.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (s.map (fun i => f i h a)).prod)
    (z : Nat → K) :
    out.eval p z = sumCoordinates (minus (minus vs x) y)
      (fun a => ∑ h : H → U, (∏ j, w j (h j)) * ((minus vs x).map (fun i => f i h a)).prod) z := by
  let rem := minus vs x
  let parts := districts g rem
  let call := fun s => identify g fuel vs s (minus vs s) e
  let law := fun (s : List Nat) (a : Nat → K) => ∑ h : H → U,
    (∏ j, w j (h j)) * (s.map (fun i => f i h a)).prod
  have sub : rem ⊆ vs := fun _ hi => (List.mem_filter.mp hi).1
  have factor (a) : (parts.map (fun s => law s a)).prod = law rem a :=
    graphDistrictFactorization g rem (order.filter _) defaultState w weights f child shared
      (fun i hi => depends i (sub hi)) locality (fun i hi => norm i (sub hi)) nonnegW
      (fun i hi => nonnegF i (sub hi)) (fun b => retainedModelSupport vs rem sub _
        (fun h => Finset.prod_nonneg (fun j _ => nonnegW j (h j))) (fun h i => f i h)
        (fun h i hi => nonnegF i hi h) overlap [] b) a
  simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, anc, bne_self_eq_false,
    aug, Bool.not_true, split, ↓reduceDIte] at success
  change (do let terms ← parts.mapM call; pure (marginal (minus rem y) (.product terms))) = .ok out at success
  cases eq : parts.mapM call with
  | error err => rw [eq] at success; contradiction
  | ok terms =>
    rw [eq] at success
    cases success
    exact (districtCallsValue parts call terms eq p law childCorrect (minus rem y) z).trans
      (congrArg (fun k => sumCoordinates (minus rem y) k z) (funext factor))

private theorem complementDistrict (g : ADMG) (vs x s : List Nat) (hs : s ∈ districts g (minus vs x)) :
    minus vs (minus vs s) = s := by
  have eq := districtOrder g (minus vs x) s hs
  have inside {i} (hi : i ∈ s) : i ∈ minus vs x := by
    rw [eq] at hi
    exact (List.mem_filter.mp hi).1
  conv_rhs => rw [eq]
  simp only [minus,List.filter_filter]
  apply List.filter_congr
  intro i hi
  by_cases h : i ∈ s
  · have hx := (List.mem_filter.mp (inside h)).2
    simp [hi,h]; simpa using hx
  · simp [h,hi]

/-- Soundness of every successful recursive ID call in a finite primitive model
with independent disturbances and full support of the original observed law. -/
theorem identifySound {K H U : Type*} [Fintype K] [Fintype H] [Fintype U] [DecidableEq H]
    (g : ADMG) (original : List Nat) (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1) (nonnegW : ∀ j u, 0 ≤ w j u)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ original, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (locality : ∀ h i j, i ≠ j → (j,i) ∉ g.directed → ∀ a x,
      f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ original, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (nonnegF : ∀ i ∈ original, ∀ h a, 0 ≤ f i h a)
    (overlap : ∀ a, 0 < ∑ h : H → U, (∏ j, w j (h j)) * (original.map (fun i => f i h a)).prod)
    (p : (Nat → K) → ℝ) (fuel : Nat) (vs y x : List Nat) (e out : Expr)
    (sub : vs ⊆ original) (order : vs.Pairwise (· < ·)) (inside : y ⊆ minus vs x)
    (model : ∀ a, e.eval p a = ∑ h : H → U, (∏ j, w j (h j)) * (vs.map (fun i => f i h a)).prod)
    (success : identify g fuel vs y x e = .ok out) (z : Nat → K) :
    out.eval p z = sumCoordinates (minus (minus vs x) y)
      (fun a => ∑ h : H → U, (∏ j, w j (h j)) * ((minus vs x).map (fun i => f i h a)).prod) z := by
  let weight := fun h : H → U => ∏ j, w j (h j)
  let law := fun (nodes : List Nat) (a : Nat → K) => ∑ h, weight h * (nodes.map (fun i => f i h a)).prod
  have pos (nodes) (ss : nodes ⊆ original) (xs) (a) : 0 < sumCoordinates xs (law nodes) a :=
    retainedModelSupport original nodes ss weight (fun h => Finset.prod_nonneg (fun j _ => nonnegW j (h j)))
      (fun h i => f i h) (fun h i hi => nonnegF i hi h) overlap xs a
  have loc (i j : Nat) (lt : i < j) (h) := locality h i j lt.ne (fun edge => (Nat.lt_asymm lt (earlier j i edge)))
  induction fuel generalizing vs y x e out z with
  | zero => simp [identify] at success
  | succ n ih =>
    by_cases empty : x.isEmpty = true
    · have hx : x = [] := List.isEmpty_iff.mp empty
      subst x
      change Except.ok (marginal (minus vs y) e) = Except.ok out at success
      injection success with success
      subst out
      have eq : e.eval p = law vs := funext model
      simp [minus, marginalEval, eq, law, weight]
    have treated : x.isEmpty = false := Bool.eq_false_iff.mpr empty
    let an := ancestors g vs y
    have yvs : y ⊆ vs := fun _ hi => (List.mem_filter.mp (inside hi)).1
    have anEq : vs.filter (fun i => decide (i ∈ an)) = an := ancestorOrder g vs y yvs
    have anSub : an ⊆ vs := by
      intro i hi
      rw [← anEq] at hi
      exact (List.mem_filter.mp hi).1
    by_cases restr : an ≠ vs
    · apply identifyAncestorStep g vs y x inside order earlier weight (fun h i => f i h) locality
        (fun h i hi => norm i (sub hi) h) n e out p model treated restr success _ z
      dsimp only
      intro q qm ok a
      apply ih an y (x.filter an.contains) q out (fun _ hi => sub (anSub hi)) _ _ qm ok a
      · rw [← anEq]; exact order.filter _
      · intro i hi
        have ha := ancestorSearchComplete g vs y yvs hi .refl
        have hx := (List.mem_filter.mp (inside hi)).2
        have hx2 : i ∉ x := by simpa using hx
        simp [minus,an,ha,hx2]
    have anc : ancestors g vs y = vs := not_ne_iff.mp restr
    let rem := minus vs x
    let extra := minus rem (ancestors g rem y)
    by_cases aug : extra.isEmpty = false
    · apply identifyAugmentStep g vs y x inside order earlier weight (fun h i => f i h) locality
        (fun h i hi => norm i (sub hi) h) n e out p treated anc extra rfl aug success _ z
      intro ok a
      apply ih vs y (x ++ extra) e out sub order _ model ok a
      intro i hi
      have hr := inside hi
      have hx : i ∉ x := by simpa using (List.mem_filter.mp hr).2
      have hv := (List.mem_filter.mp hr).1
      have ha := ancestorSearchComplete g rem y inside hi .refl
      simp [minus, extra, hv, hx, ha]
    have noAug : extra.isEmpty = true := Bool.eq_true_of_not_eq_false aug
    have ov (a) : 0 < law vs a := pos vs sub [] a
    by_cases split : 1 < (districts g rem).length
    · apply identifySplitStep g vs y x order defaultState w weights f child shared
        (fun i hi => depends i (sub hi)) loc (fun i hi => norm i (sub hi)) nonnegW
        (fun i hi => nonnegF i (sub hi)) ov n e out p treated anc noAug split success _ z
      intro s hs q ok a
      have eq := complementDistrict g vs x s hs
      have result := ih vs s (minus vs s) e q sub order (by rw [eq]; exact fun _ h => h) model ok a
      rw [eq] at result
      have emptyList : minus s s = [] := List.filter_eq_nil_iff.mpr (fun i hi => by simp [hi])
      simpa only [emptyList,sumCoordinates] using result
    have single := Nat.le_of_not_gt split
    have support (a left i right) (_ : vs = left ++ i :: right) :
        sumCoordinates (minus vs left) (e.eval p) a ≠ 0 := by
      rw [show e.eval p = law vs from funext model]
      exact (pos vs sub _ a).ne'
    by_cases hedge : districts g vs = [vs]
    · simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, anc, bne_self_eq_false,
        noAug, Bool.not_true, split, hedge, beq_self_eq_true, rem, extra] at success
      contradiction
    by_cases endAt : rem ∈ districts g vs
    · have v := identifyDistrictTerminal g vs order y x n defaultState w weights f child shared
        (fun i hi => depends i (sub hi)) loc (fun i hi => norm i (sub hi)) e p model support
        treated anc noAug single hedge endAt z
      simpa only [success, Except.toOption, Option.map, Option.some.injEq] using v
    generalize look : (districts g vs).find? (fun s => rem.all s.contains) = found
    cases found with
    | none =>
      have absent : (districts g vs).contains rem = false := by simpa using endAt
      simp only [identify, treated, Bool.false_eq_true, ↓reduceIte, anc, bne_self_eq_false,
        noAug, Bool.not_true, split, beq_eq_false_iff_ne.mpr hedge, absent, look, rem, extra] at success
      contradiction
    | some t =>
      apply identifyDistrictChildStep g vs order y x t n defaultState w weights f child shared
        (fun i hi => depends i (sub hi)) loc (fun i hi => norm i (sub hi)) e p model support
        treated anc noAug single hedge endAt look _ out success z
      intro q qm qout childOk a
      have tEq := districtOrder g vs t (List.mem_of_find?_eq_some look)
      apply ih t y (x.filter t.contains) q qout _ _ _ qm childOk a
      · intro i hi
        rw [tEq] at hi
        exact sub (List.mem_filter.mp hi).1
      · rw [tEq]
        exact order.filter _
      · rw [districtChildUntreated g vs x t look]
        exact inside

/-- Once the hedge branch is excluded, recursion into an original
district strictly decreases the number of vertices. -/
theorem districtRecursionShrinks (g : ADMG) (vs t : List Nat)
    (split : districts g vs ≠ [vs]) (ht : t ∈ districts g vs) : t.length < vs.length := by
  by_contra! h
  have order := districtOrder g vs t ht
  have len := List.length_filter_le t.contains vs
  have orderedLength := congrArg List.length order
  have eqlen : (vs.filter t.contains).length = vs.length := by omega
  have same : t = vs := order.trans (List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp eqlen))
  subst t
  have only (s) (hs : s ∈ districts g vs) : s = vs := by
    obtain ⟨a, ha, eq⟩ := (districtListMembership g vs s).mp hs
    have inside : a ∈ s := eq ▸ (districtReachable g vs ha).2 .refl
    exact (uniqueDistrict g vs ha).unique ⟨hs,inside⟩ ⟨ht,ha⟩
  apply split
  have distinct := districtsNodup g vs
  cases e : districts g vs with
  | nil => simp [e] at ht
  | cons a tail =>
    have head := only a (by simp [e])
    subst a
    cases tail with
    | nil => rfl
    | cons b bs =>
      have hb := only b (by simp [e])
      simp [e,hb] at distinct

/-- Adding a nonempty set of remaining vertices to the intervention
strictly reduces the remaining vertex count. -/
theorem augmentInterventionShrinks (vs x w : List Nat) (nonempty : w ≠ [])
    (inside : w ⊆ minus vs x) : (minus vs (x ++ w)).length < (minus vs x).length := by
  have eq : minus vs (x ++ w) = minus (minus vs x) w := by
    unfold minus
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    simp [Bool.and_comm]
  rw [eq]
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil w nonempty
  exact List.length_filter_lt_length_iff_exists.mpr ⟨v, inside hv, by simp [hv]⟩

/-- Each factor in the district product leaves strictly fewer
unintervened vertices in its recursive query. -/
theorem factorRecursionShrinks (g : ADMG) (vs x s : List Nat)
    (many : 1 < (districts g (minus vs x)).length)
    (hs : s ∈ districts g (minus vs x)) :
    (minus vs (minus vs s)).length < (minus vs x).length := by
  have split : districts g (minus vs x) ≠ [minus vs x] := by
    intro h
    simp [h] at many
  have shorter := districtRecursionShrinks g _ _ split hs
  have order := districtOrder g _ _ hs
  have eq : minus vs (minus vs s) = s := by
    conv_rhs => rw [order]
    unfold minus
    rw [List.filter_filter]
    apply List.filter_congr
    intro v hv
    by_cases h : v ∈ s
    · have hr : v ∈ minus vs x := List.mem_of_mem_filter (order ▸ h)
      have hx := (List.mem_filter.mp hr).2
      simpa [hv, h] using hx
    · simp [hv, h]
  simpa [eq] using shorter

/-- With a nonempty current graph the last ancestor-search pass filters
the graph order. A proper restriction therefore drops a vertex. -/
theorem ancestorRecursionShrinks (g : ADMG) (vs y : List Nat) (nonempty : vs ≠ [])
    (changed : ancestors g vs y ≠ vs) : (ancestors g vs y).length < vs.length := by
  cases vs with
  | nil => contradiction
  | cons a rest =>
    simp only [ancestors, closure, List.length_cons, Nat.fold_succ] at changed ⊢
    generalize (fun v => _ || _) = pred at changed ⊢
    have bound := List.length_filter_le pred (a :: rest)
    by_contra! h
    have equal : ((a :: rest).filter pred).length = (a :: rest).length := by
      simpa only [List.length_cons] using Nat.le_antisymm bound h
    exact changed (List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp equal))

/-- A natural-number bound on the number of consecutive decreasing calls. -/
def recursionRank (vs x : List Nat) : Nat := vs.length ^ 2 + (minus vs x).length

theorem rankDropsWithGraph (vs x child childX : List Nat) (h : child.length < vs.length) :
    recursionRank child childX < recursionRank vs x := by
  have cap := List.length_filter_le (fun v => !childX.contains v) child
  change (minus child childX).length ≤ child.length at cap
  have squares := Nat.pow_le_pow_left (show child.length + 1 ≤ vs.length from h) 2
  unfold recursionRank
  nlinarith

theorem rankDropsWithinGraph (vs x childX : List Nat)
    (h : (minus vs childX).length < (minus vs x).length) :
    recursionRank vs childX < recursionRank vs x := Nat.add_lt_add_left h _

private theorem factorsAvoidError (parts : List (List Nat))
    (err : Failure) (f : List Nat → Except Failure Expr)
    (safe : ∀ s ∈ parts, f s ≠ .error err) :
    parts.mapM f ≠ .error err := by
  induction parts with
  | nil => intro bad; cases bad
  | cons a as ih =>
    rw [List.mapM_cons]
    cases ha : f a with
    | error e =>
      have h := safe a (by simp)
      simpa [ha, Except.bind, Bind.bind] using h
    | ok b =>
      have h := ih (fun s hs => safe s (by simp [hs]))
      cases ht : as.mapM f with
      | error e => simpa [ht, Except.bind, Bind.bind] using h
      | ok bs => intro bad; cases bad

/-- Structural conditions at the recursive call which emits a hedge. -/
structure HedgeStage (g : ADMG) (big small : List Nat) : Prop where
  nested : small ⊆ big
  removed : ∃ v ∈ big, v ∉ small
  connected : districts g big = [big]
  innerDistrict : small ≠ [] → districts g small = [small]
  targetHistory : ∃ targets, ancestors g big targets = big ∧
    ∀ v ∈ small, v ∈ ancestors g small targets

/-- All vertices can reach a common set of stage targets without leaving
their respective induced graphs. -/
def ReachesTargets (g : ADMG) (vs targets : List Nat) : Prop :=
  ∀ v ∈ vs, ∃ t ∈ targets, Relation.ReflTransGen
    (fun i j => i ∈ vs ∧ j ∈ vs ∧ (i,j) ∈ g.directed) v t

/-- At district factorization, the new targets can be the entire district.
Compose their paths to the current targets with the latter's paths back to
the original query, all inside the original intervention-free graph. -/
theorem factorTargetPaths (g : ADMG) (remaining targets originalFree originalY s : List Nat)
    (inside : targets ⊆ remaining) (free : remaining ⊆ originalFree)
    (stable : minus remaining (ancestors g remaining targets) = [])
    (part : s ∈ districts g remaining)
    (prior : ∀ t ∈ targets, ∃ y ∈ originalY, Relation.ReflTransGen
      (fun i j => i ∈ originalFree ∧ j ∈ originalFree ∧ (i,j) ∈ g.directed) t y) :
    ∀ v ∈ s, ∃ y ∈ originalY, Relation.ReflTransGen
      (fun i j => i ∈ originalFree ∧ j ∈ originalFree ∧ (i,j) ∈ g.directed) v y := by
  intro v hv
  have hvR : v ∈ remaining := List.mem_of_mem_filter (districtOrder g remaining s part ▸ hv)
  have found : v ∈ ancestors g remaining targets := by
    by_contra missing
    have bad : v ∈ minus remaining (ancestors g remaining targets) :=
      List.mem_filter.mpr ⟨hvR,by simpa using missing⟩
    simp [stable] at bad
  obtain ⟨t,ht,path⟩ := ancestorSearchSound g remaining targets inside v found
  obtain ⟨y,hy,tail⟩ := prior t ht
  exact ⟨y,hy,(path.mono (fun _ _ e => ⟨free e.1,free e.2.1,e.2.2⟩)).trans tail⟩

def PathsToOriginal (g : ADMG) (free original current : List Nat) : Prop :=
  ∀ t ∈ current, ∃ y ∈ original, Relation.ReflTransGen
    (fun i j => i ∈ free ∧ j ∈ free ∧ (i,j) ∈ g.directed) t y

private theorem restrictRemaining (vs t x : List Nat) (sub : t ⊆ vs) :
    minus t (x.filter t.contains) ⊆ minus vs x := by
  intro i hi
  have a := (List.mem_filter.mp hi).1
  have b := (List.mem_filter.mp hi).2
  simp [minus,a,sub a] at b ⊢
  exact b

private theorem identifyAvoidsInvalid (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (err : Failure) (valid : Prop) (free original : List Nat)
    (internal : ∀ a b, HedgeStage g a b → (valid → ∃ t, t ≠ [] ∧ t ⊆ b ∧ ReachesTargets g a t ∧ ReachesTargets g b t ∧ PathsToOriginal g free original t ∧ b ⊆ free) → err ≠ .hedge a b)
    (query : valid → y ≠ [] ∧ y ⊆ minus vs x)
    (trace : valid → minus vs x ⊆ free ∧ PathsToOriginal g free original y)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel) :
    identify g fuel vs y x p ≠ .error err := by
  induction fuel generalizing vs y x p with
  | zero => omega
  | succ n ih =>
    rw [identify]
    split
    · intro h; cases h
    · rename_i active
      have nonempty : vs ≠ [] := by
        rintro rfl
        cases x with
        | nil => simp at active
        | cons a as => simpa using inside (show a ∈ a :: as by simp)
      dsimp only
      split
      · rename_i changed
        have drop := rankDropsWithGraph vs x _ (x.filter (ancestors g vs y).contains)
          (ancestorRecursionShrinks g vs y nonempty (by simpa using changed))
        have restrictQuery (h : valid) : y ≠ [] ∧ y ⊆ minus (ancestors g vs y) (x.filter (ancestors g vs y).contains) := by
          obtain ⟨hn,sub⟩ := query h
          refine ⟨hn,fun i hi => List.mem_filter.mpr ⟨?_,?_⟩⟩
          · exact ancestorSearchComplete g vs y (fun _ ht => List.mem_of_mem_filter (sub ht)) hi .refl
          · have hx : i ∉ x := by simpa using (List.mem_filter.mp (sub hi)).2
            simp [hx]
        have traceA (h : valid) : minus (ancestors g vs y) (x.filter (ancestors g vs y).contains) ⊆ free ∧ PathsToOriginal g free original y := by
          refine ⟨List.Subset.trans (restrictRemaining _ _ _ ?_) (trace h).1,(trace h).2⟩
          cases vs with
          | nil => contradiction
          | cons a rest =>
            simp only [ancestors,closure,List.length_cons,Nat.fold_succ]
            exact fun _ hi => List.mem_of_mem_filter hi
        simpa using ih (ancestors g vs y) y (x.filter (ancestors g vs y).contains) _ restrictQuery traceA (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2) (by omega)
      · rename_i unchanged
        split
        · rename_i grow
          let w := minus (minus vs x) (ancestors g (minus vs x) y)
          have hw : w ≠ [] := by simpa [w] using grow
          have sub : w ⊆ minus vs x := fun _ h => List.mem_of_mem_filter h
          have drop := rankDropsWithinGraph _ _ _ (augmentInterventionShrinks vs x w hw sub)
          have cover : x ++ w ⊆ vs := by
            intro a ha
            exact (List.mem_append.mp ha).elim (fun h => inside h) (fun h => List.mem_of_mem_filter (sub h))
          have growQuery (h : valid) : y ≠ [] ∧ y ⊆ minus vs (x ++ w) := by
            obtain ⟨hn,subY⟩ := query h
            refine ⟨hn,fun i hi => ?_⟩
            have hiA := ancestorSearchComplete g (minus vs x) y subY hi .refl
            have hiX : i ∉ x := by simpa using (List.mem_filter.mp (subY hi)).2
            have hiW : i ∉ w := fun hw => (by simpa [hiA] using (List.mem_filter.mp hw).2 : False)
            simp [minus,hiX,hiW,List.mem_of_mem_filter (subY hi)]
          simpa using ih vs y _ p growQuery (fun h => ⟨fun i hi => (trace h).1 (by
            have hV := (List.mem_filter.mp hi).1
            have hX := (List.mem_filter.mp hi).2
            simp [minus,hV] at hX ⊢
            exact hX.1), (trace h).2⟩) cover (by omega)
        · rename_i noGrowth
          split
          · rename_i many
            have safe := factorsAvoidError (districts g (minus vs x)) err
              (fun s => identify g n vs s (minus vs s) p) (by
                intro s hs
                have drop := rankDropsWithinGraph _ _ _ (factorRecursionShrinks g vs x s many hs)
                obtain ⟨a,ha,eq⟩ := (districtListMembership g _ s).mp hs
                have has : a ∈ s := eq ▸ (districtReachable g _ ha).2 .refl
                have ord := districtOrder g _ s hs
                refine ih vs s (minus vs s) p ?_ ?_ (fun _ h => List.mem_of_mem_filter h) (by omega)
                · intro _
                  refine ⟨fun nil => by simpa [nil] using has, fun i hi => ?_⟩
                  have hv : i ∈ vs := List.mem_of_mem_filter (List.mem_of_mem_filter (ord ▸ hi))
                  simp [minus,hv,hi]
                · intro h
                  have subS : s ⊆ minus vs x := fun _ hi => List.mem_of_mem_filter (ord ▸ hi)
                  refine ⟨fun i hi => (trace h).1 (subS ?_),factorTargetPaths _ _ _ _ _ _ (query h).2 (trace h).1 (by simpa using noGrowth) hs (trace h).2⟩
                  have hV := (List.mem_filter.mp hi).1
                  have hS := (List.mem_filter.mp hi).2
                  simpa [minus,hV] using hS
                )
            cases h : (districts g (minus vs x)).mapM (fun s => identify g n vs s (minus vs s) p) with
            | ok fs => intro bad; cases bad
            | error e => intro bad; cases bad; exact safe h
          · rename_i single
            split
            · rename_i full
              intro bad
              have smallAnc (v : Nat) (hv : v ∈ minus vs x) :
                  v ∈ ancestors g (minus vs x) y := by
                apply Classical.byContradiction
                intro missing
                have present : v ∈ minus (minus vs x) (ancestors g (minus vs x) y) :=
                  List.mem_filter.mpr ⟨hv, by simpa using missing⟩
                have nil : minus (minus vs x) (ancestors g (minus vs x) y) = [] := by
                  simpa using noGrowth
                simpa [nil] using present
              have fullAnc : ancestors g vs y = vs := by simpa using unchanged
              apply internal vs (minus vs x) _ _ (Except.error.inj bad).symm
              · refine ⟨fun _ h => List.mem_of_mem_filter h, ?_, by simpa using full,
                  fun hn => soleDistrict _ _ hn (by omega), y, fullAnc, smallAnc⟩
                obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil x (by simpa using active)
                exact ⟨v,inside hv,by simp [minus,hv]⟩
              · intro h
                obtain ⟨hn,sub⟩ := query h
                refine ⟨y,hn,sub,?_,?_,(trace h).2,(trace h).1⟩
                · intro v hv
                  exact ancestorSearchSound g vs y (fun _ ht => List.mem_of_mem_filter (sub ht))
                    v (fullAnc.symm ▸ hv)
                · exact fun v hv => ancestorSearchSound g _ y sub v (smallAnc v hv)
            · rename_i splitGraph
              split
              · intro bad; cases bad
              · split
                · rename_i t found
                  have drop := rankDropsWithGraph vs x t (x.filter t.contains)
                    (districtRecursionShrinks g vs t (by simpa using splitGraph) (List.mem_of_find?_eq_some found))
                  have subTvs : t ⊆ vs := fun _ ht => List.mem_of_mem_filter (districtOrder g vs t (List.mem_of_find?_eq_some found) ▸ ht)
                  refine ih t y (x.filter t.contains) _ ?_ (fun h => ⟨List.Subset.trans (restrictRemaining _ _ _ subTvs) (trace h).1,(trace h).2⟩) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2) (by omega)
                  intro h
                  obtain ⟨hn,subY⟩ := query h
                  refine ⟨hn,fun i hi => ?_⟩
                  have subT : ∀ a ∈ minus vs x, a ∈ t := by
                    simpa using List.find?_some (p := fun t : List Nat => (minus vs x).all t.contains) found
                  have hx : i ∉ x := by simpa using (List.mem_filter.mp (subY hi)).2
                  simp [minus,hx,subT i (subY hi)]
                · rename_i absent
                  exfalso
                  by_cases empty : minus vs x = []
                  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil vs nonempty
                    obtain ⟨t,ht,_⟩ := districtCover g vs ha
                    exact (List.find?_eq_none.mp absent t ht) (by simp [empty])
                  · obtain ⟨t,found,_⟩ := lookupDistrict g (minus vs x) vs
                      (fun _ h => List.mem_of_mem_filter h) empty (by omega)
                    rw [absent] at found
                    contradiction

theorem identifyOnlyHedge (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (err : Failure) (internal : ∀ a b, err ≠ .hedge a b)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel) :
    identify g fuel vs y x p ≠ .error err :=
  identifyAvoidsInvalid g fuel vs y x p err False [] [] (fun a b _ _ => internal a b) False.elim False.elim inside enough

theorem reportedHedgeStage (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    HedgeStage g big small := by
  by_contra missing
  apply identifyAvoidsInvalid g fuel vs y x p (.hedge big small) False [] [] _ False.elim False.elim inside enough reported
  intro a b stage _ eq
  cases eq
  exact missing stage

private theorem reportedOriginalQuery (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    ∃ t, t ≠ [] ∧ t ⊆ small ∧ ReachesTargets g big t ∧ ReachesTargets g small t ∧ PathsToOriginal g (minus vs x) y t ∧ small ⊆ minus vs x := by
  by_contra missing
  apply identifyAvoidsInvalid g fuel vs y x p _ True (minus vs x) y _ (fun _ => ⟨outcome,untreated⟩)
    (fun _ => ⟨fun _ h => h,fun t ht => ⟨t,ht,.refl⟩⟩) inside enough reported
  intro a b _ found eq
  cases eq
  exact missing (found trivial)

theorem reportedOriginalPaths (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    ∃ t, t ≠ [] ∧ t ⊆ small ∧ ReachesTargets g big t ∧ ReachesTargets g small t ∧ PathsToOriginal g (minus vs x) y t := by
  obtain ⟨t,hn,sub,large,inner,paths,_⟩ := reportedOriginalQuery g fuel vs y x p inside enough outcome untreated big small reported
  exact ⟨t,hn,sub,large,inner,paths⟩

/-- Every vertex in the inner district is untouched by the original intervention. -/
theorem reportedInnerUntreated (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    ∀ v ∈ small, v ∈ vs ∧ v ∉ x := by
  obtain ⟨_,_,_,_,_,_,sub⟩ := reportedOriginalQuery g fuel vs y x p inside enough outcome untreated big small reported
  intro v hv
  simpa [minus] using sub hv

/-- At factorization, a connected reported outer set crossing the boundary
of the selected district must meet the parent's intervention. -/
theorem factorPreservesTreatmentHit (g : ADMG) (vs x s big : List Nat)
    (part : s ∈ districts g (minus vs x)) (contained : big ⊆ vs)
    (connected : districts g big = [big]) (overlap : ∃ a ∈ big, a ∈ s)
    (hit : ∃ b ∈ big, b ∈ minus vs s) : ∃ v ∈ big, v ∈ x := by
  by_contra absent
  have free : big ⊆ minus vs x := by
    intro i hi
    have hx : i ∉ x := fun h => absent ⟨i,hi,h⟩
    simp [minus,contained hi,hx]
  have self : big ∈ districts g big := by simp [connected]
  obtain ⟨t,⟨ht,sub⟩,_⟩ := districtRestriction g big (minus vs x) big free self
  obtain ⟨a,ha,has⟩ := overlap
  have same := (uniqueDistrict g (minus vs x) (free ha)).unique ⟨ht,sub ha⟩ ⟨part,has⟩
  obtain ⟨b,hb,hout⟩ := hit
  have hs : b ∈ s := same ▸ sub hb
  simpa [hs] using (List.mem_filter.mp hout).2

/-- An outer district reported after intervention enlargement cannot meet
only newly added treatments. Its directed paths to the child targets would
then put every outer vertex among the ancestors excluded from enlargement. -/
theorem enlargementPreservesTreatmentHit (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (big small : List Nat) (contained : big ⊆ vs) (outcome : y ≠ []) (originalY : y ⊆ minus vs x) :
    let remaining := minus vs x
    let enlarged := x ++ minus remaining (ancestors g remaining y)
    enlarged ⊆ vs → y ⊆ minus vs enlarged → recursionRank vs enlarged < fuel →
    identify g fuel vs y enlarged p = .error (.hedge big small) →
    (∃ v ∈ big, v ∈ enlarged) → ∃ v ∈ big, v ∈ x := by
  intro remaining enlarged inside untreated enough reported hit
  obtain ⟨roots,_,_,outer,_,toY⟩ :=
    reportedOriginalPaths g fuel vs y enlarged p inside enough outcome untreated big small reported
  by_contra absent
  have free : big ⊆ remaining := by
    intro v hv
    have hx : v ∉ x := fun h => absent ⟨v,hv,h⟩
    simp [remaining,minus,contained hv,hx]
  have childFree : minus vs enlarged ⊆ remaining := by
    intro v hv
    have hV := (List.mem_filter.mp hv).1
    have hX := (List.mem_filter.mp hv).2
    simp [enlarged] at hX
    simp [remaining,minus,hV,hX.1]
  obtain ⟨v,hv,hitV⟩ := hit
  obtain ⟨r,hr,path⟩ := outer v hv
  obtain ⟨t,ht,tail⟩ := toY r hr
  have ancestor := ancestorSearchComplete g remaining y originalY ht
    ((path.mono (fun _ _ e => ⟨free e.1,free e.2.1,e.2.2⟩)).trans
      (tail.mono (fun _ _ e => ⟨childFree e.1,childFree e.2.1,e.2.2⟩)))
  rcases List.mem_append.mp hitV with h | h
  · exact absent ⟨v,hv,h⟩
  · simpa [ancestor] using (List.mem_filter.mp h).2

/-- Trace a reported outer district through all recursive calls to an
intervention vertex in the original query. -/
theorem reportedOuterTreated (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (big small : List Nat) (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    big ⊆ vs ∧ ∃ v ∈ big, v ∈ x := by
  classical
  induction fuel generalizing vs y x p with
  | zero => cases reported
  | succ n ih =>
    rw [identify] at reported
    split at reported
    · cases reported
    · rename_i active
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil x (by simpa using active)
      have nonempty : vs ≠ [] := fun nil => by simpa [nil] using inside ha
      dsimp only at reported
      split at reported
      · rename_i changed
        let an := ancestors g vs y
        have sub : an ⊆ vs := by
          cases vs with
          | nil => contradiction
          | cons a rest =>
            simp only [an,ancestors,closure,List.length_cons,Nat.fold_succ]
            exact fun _ hi => List.mem_of_mem_filter hi
        have drop := rankDropsWithGraph vs x an (x.filter an.contains)
          (ancestorRecursionShrinks g vs y nonempty (by simpa using changed))
        have targets : y ⊆ minus an (x.filter an.contains) := by
          intro t ht
          have found : t ∈ an := ancestorSearchComplete g vs y
            (fun _ h => List.mem_of_mem_filter (untreated h)) ht .refl
          have hx : t ∉ x := by simpa using (List.mem_filter.mp (untreated ht)).2
          simp [minus,found,hx]
        obtain ⟨contained,v,hv,hx⟩ := ih an y (x.filter an.contains) _
          (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2) (by omega) outcome targets (by simpa using reported)
        exact ⟨contained.trans sub,v,hv,List.mem_of_mem_filter hx⟩
      · split at reported
        · rename_i grow
          let w := minus (minus vs x) (ancestors g (minus vs x) y)
          have sub : w ⊆ minus vs x := fun _ h => List.mem_of_mem_filter h
          have cover : x ++ w ⊆ vs := fun _ h => (List.mem_append.mp h).elim
            (fun hx => inside hx) (fun hw => List.mem_of_mem_filter (sub hw))
          have drop := rankDropsWithinGraph _ _ _ (augmentInterventionShrinks vs x w (by simpa [w] using grow) sub)
          have targets : y ⊆ minus vs (x ++ w) := by
            intro t ht
            have anc := ancestorSearchComplete g (minus vs x) y untreated ht .refl
            have hx : t ∉ x := by simpa using (List.mem_filter.mp (untreated ht)).2
            have hw : t ∉ w := fun h => (by simpa [anc] using (List.mem_filter.mp h).2 : False)
            simp [minus,hx,hw,List.mem_of_mem_filter (untreated ht)]
          obtain ⟨contained,hit⟩ := ih vs y (x ++ w) p cover (by omega) outcome targets (by simpa using reported)
          exact ⟨contained,enlargementPreservesTreatmentHit g n vs y x p big small contained outcome
            untreated cover targets (by change recursionRank vs (x ++ w) < n; omega) (by simpa using reported) hit⟩
        · split at reported
          · rename_i many
            by_contra absent
            have safe := factorsAvoidError (districts g (minus vs x)) (.hedge big small)
              (fun s => identify g n vs s (minus vs s) p) (by
                intro s hs child
                have drop := rankDropsWithinGraph _ _ _ (factorRecursionShrinks g vs x s many hs)
                have ord := districtOrder g _ s hs
                obtain ⟨b,hb,eq⟩ := (districtListMembership g _ s).mp hs
                have has : b ∈ s := eq ▸ (districtReachable g _ hb).2 .refl
                have hn : s ≠ [] := fun nil => by simpa [nil] using has
                have sub : minus vs s ⊆ vs := fun _ h => List.mem_of_mem_filter h
                have targets : s ⊆ minus vs (minus vs s) := by
                  intro i hi
                  have hv : i ∈ vs := List.mem_of_mem_filter (List.mem_of_mem_filter (ord ▸ hi))
                  simp [minus,hi,hv]
                obtain ⟨contained,hit⟩ := ih vs s (minus vs s) p sub (by omega) hn targets child
                obtain ⟨roots,nr,inner,_,_,_,unt⟩ :=
                  reportedOriginalQuery g n vs s (minus vs s) p sub (by omega) hn targets big small child
                obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil roots nr
                have stage := reportedHedgeStage g n vs s (minus vs s) p sub (by omega) big small child
                have free := unt (inner hr)
                have hv := (List.mem_filter.mp free).1
                have mem : r ∈ s := by simpa [minus,hv] using (List.mem_filter.mp free).2
                exact absent ⟨contained,factorPreservesTreatmentHit g vs x s big hs contained stage.connected
                  ⟨r,stage.nested (inner hr),mem⟩ hit⟩)
            cases h : (districts g (minus vs x)).mapM (fun s => identify g n vs s (minus vs s) p) with
            | ok fs => simp [h,Bind.bind,Except.bind,Pure.pure,Except.pure] at reported
            | error e => simp [h,Bind.bind,Except.bind,Pure.pure,Except.pure] at reported; subst e; exact safe h
          · split at reported
            · have eq : Failure.hedge vs (minus vs x) = .hedge big small := Except.error.inj reported
              cases eq
              exact ⟨fun _ h => h,a,inside ha,ha⟩
            · rename_i splitGraph
              split at reported
              · cases reported
              · split at reported
                · rename_i t found
                  have ht := List.mem_of_find?_eq_some found
                  have sub : t ⊆ vs := fun _ hi => List.mem_of_mem_filter (districtOrder g vs t ht ▸ hi)
                  have drop := rankDropsWithGraph vs x t (x.filter t.contains)
                    (districtRecursionShrinks g vs t (by simpa using splitGraph) ht)
                  have contains : ∀ i ∈ minus vs x, i ∈ t := by
                    simpa using List.find?_some (p := fun t : List Nat => (minus vs x).all t.contains) found
                  have targets : y ⊆ minus t (x.filter t.contains) := by
                    intro i hi
                    have hx : i ∉ x := by simpa using (List.mem_filter.mp (untreated hi)).2
                    simp [minus,hx,contains i (untreated hi)]
                  obtain ⟨contained,v,hv,hx⟩ := ih t y (x.filter t.contains) _
                    (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2) (by omega) outcome targets (by simpa using reported)
                  exact ⟨contained.trans sub,v,hv,List.mem_of_mem_filter hx⟩
                · cases reported

theorem reportedCommonTargets (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    ∃ t, t ≠ [] ∧ t ⊆ small ∧ ReachesTargets g big t ∧ ReachesTargets g small t := by
  obtain ⟨t,hn,sub,large,inner,_⟩ := reportedOriginalPaths g fuel vs y x p inside enough outcome untreated big small reported
  exact ⟨t,hn,sub,large,inner⟩

/-- Prune the directed edges to a single successor at every nonroot.
The same choice works inside the smaller district. In a DAG these
subgraphs are directed forests with the same roots. -/
theorem reportedRoutedForest (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    ∃ roots : List Nat, roots ≠ [] ∧ roots ⊆ small ∧ PathsToOriginal g (minus vs x) y roots ∧ ∃ next : Nat → Option Nat,
      (∀ v ∈ roots, next v = none) ∧
      (∀ v ∈ big, v ∉ roots → ∃ w ∈ big, next v = some w ∧ (v,w) ∈ g.directed ∧
        (v ∈ small → w ∈ small)) := by
  classical
  obtain ⟨roots,hn,sub,outer,inner,paths⟩ :=
    reportedOriginalPaths g fuel vs y x p inside enough outcome untreated big small reported
  have nest := (reportedHedgeStage g fuel vs y x p inside enough big small reported).nested
  have step (domain : List Nat) (reach : ReachesTargets g domain roots)
      (v : Nat) (hv : v ∈ domain) (nr : v ∉ roots) :
      ∃ w ∈ domain, (v,w) ∈ g.directed := by
    obtain ⟨t,ht,path⟩ := reach v hv
    rcases path.cases_head with h | ⟨w,edge,_⟩
    · exact False.elim (nr (h ▸ ht))
    · exact ⟨w,edge.2.1,edge.2.2⟩
  have chooseEdge (v : Nat) (hv : v ∈ big ∧ v ∉ roots) :
      ∃ w ∈ big, (v,w) ∈ g.directed ∧ (v ∈ small → w ∈ small) := by
    by_cases h : v ∈ small
    · obtain ⟨w,hw,edge⟩ := step small inner v h hv.2
      exact ⟨w,nest hw,edge,fun _ => hw⟩
    · obtain ⟨w,hw,edge⟩ := step big outer v hv.1 hv.2
      exact ⟨w,hw,edge,fun hs => (h hs).elim⟩
  let next := fun v => if hv : v ∈ big ∧ v ∉ roots then some (chooseEdge v hv).choose else none
  refine ⟨roots,hn,sub,paths,next,fun v hv => by simp [next,hv],?_⟩
  intro v hv nr
  have h := (chooseEdge v ⟨hv,nr⟩).choose_spec
  exact ⟨_,h.1,by simp [next,hv,nr],h.2⟩

theorem reportedForestEdges (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small)) :
    ∃ roots : List Nat, roots ≠ [] ∧ roots ⊆ small ∧ ∃ next : Nat → Option Nat,
      (∀ v ∈ roots, next v = none) ∧
      (∀ v ∈ big, v ∉ roots → ∃ w ∈ big, next v = some w ∧ (v,w) ∈ g.directed ∧
        (v ∈ small → w ∈ small)) := by
  obtain ⟨r,hn,sub,_,next,sinks,edges⟩ :=
    reportedRoutedForest g fuel vs y x p inside enough outcome untreated big small reported
  exact ⟨r,hn,sub,next,sinks,edges⟩

/-- Actual bidirected paths from each vertex to any chosen root of a
single district, using only edges of the original graph. -/
theorem districtPathsToRoot (g : ADMG) (vs : List Nat) (single : districts g vs = [vs])
    (r : Nat) (hr : r ∈ vs) (v : Nat) (hv : v ∈ vs) :
    Relation.ReflTransGen (fun i j => i ∈ vs ∧ j ∈ vs ∧
      ((i,j) ∈ g.bidirected ∨ (j,i) ∈ g.bidirected)) v r := by
  let edge := fun i j => g.bidirected.contains (i,j) || g.bidirected.contains (j,i)
  have mem : closure vs [r] edge ∈ districts g vs := (districtListMembership g vs _).2 ⟨r,hr,rfl⟩
  have eq : closure vs [r] edge = vs := by simpa [single] using mem
  have path := (districtReachable g vs hr (b := v)).1 (eq.symm ▸ hv)
  exact path.mono (fun _ _ h => ⟨h.1,h.2.1,by simpa using h.2.2⟩)

/-- The finite vertices and hidden edges of the binary district model. -/
abbrev DistrictVertex (vs : List Nat) := ↥vs.toFinset

abbrev DistrictEdge (g : ADMG) (vs : List Nat) :=
  {e : DistrictVertex vs × DistrictVertex vs // (e.1.val,e.2.val) ∈ g.bidirected}

/-- Realize a single district as a binary causal model using one bit per
actual bidirected edge. The supplied successor forest must stay inside the
district and respect the directed edges and the topological ranking. -/
def graphBinaryDistrict (g : ADMG) (vs : List Nat) (single : districts g vs = [vs])
    (base : DistrictVertex vs) (next : Nat → Option Nat) (rank : Nat → Nat)
    (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v)
    (closed : ∀ u ∈ vs, ∀ v, next u = some v → v ∈ vs ∧ (u,v) ∈ g.directed) :
    GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs) := by
  let vertex (n : Nat) : DistrictVertex vs := if h : n ∈ vs.toFinset then ⟨n,h⟩ else base
  have label (n : Nat) (hn : n ∈ vs) : (vertex n).val = n := by simp [vertex,hn]
  refine { next := fun u => (next u.val).map vertex
           rank := fun u => rank u.val
           left := fun e => e.val.1
           right := fun e => e.val.2
           base := base
           ordered := ?_
           connected := ?_ }
  · intro u v eq
    obtain ⟨w,hw,ident⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨mem,edge⟩ := closed u (List.mem_toFinset.mp u.property) w hw
    exact ordered _ _ (by simpa [← ident,label w mem] using edge)
  · intro u
    have path := districtPathsToRoot g vs single base (List.mem_toFinset.mp base.property)
      u (List.mem_toFinset.mp u.property)
    have typed := Relation.ReflTransGen.lift vertex (p := fun a b =>
      ∃ e : DistrictEdge g vs, (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a))
      (fun i j (h : i ∈ vs ∧ j ∈ vs ∧ ((i,j) ∈ g.bidirected ∨ (j,i) ∈ g.bidirected)) => by
        rcases h.2.2 with edge | edge
        · exact ⟨⟨(vertex i,vertex j),by simpa [label i h.1,label j h.2.1] using edge⟩,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨⟨(vertex j,vertex i),by simpa [label i h.1,label j h.2.1] using edge⟩,Or.inr ⟨rfl,rfl⟩⟩) path
    simpa only [vertex,dif_pos u.property,dif_pos base.property] using typed

/-- The typed forest uses the given endpoints of each hidden edge and
only directed edges present in the input graph. -/
structure DistrictOnGraph {g : ADMG} {vs : List Nat}
    (m : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs)) : Prop where
  left : ∀ e, m.left e = e.val.1
  right : ∀ e, m.right e = e.val.2
  follows : ∀ u v, m.next u = some v → (u.val,v.val) ∈ g.directed

/-- Instantiate both forest models on the vertex labels of an actual ID
failure. The very same nonempty root list determines both observed supports. -/
theorem reportedBinaryRootModels (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    ∃ roots : List Nat, roots ≠ [] ∧ roots ⊆ small ∧ PathsToOriginal g (minus vs x) y roots ∧
      ∃ (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
        (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
        DistrictOnGraph outer ∧ DistrictOnGraph inner ∧
        (∀ v, outer.next v = none ↔ v.val ∈ roots) ∧
        (∀ v, inner.next v = none ↔ v.val ∈ roots) ∧
        Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
        Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} := by
  classical
  obtain ⟨roots,hn,sub,paths,next,sinks,edges⟩ :=
    reportedRoutedForest g fuel vs y x p inside enough outcome untreated big small reported
  have stage := reportedHedgeStage g fuel vs y x p inside enough big small reported
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil roots hn
  have both (u : Nat) (hu : u ∈ big) (v : Nat) (eq : next u = some v) :
      v ∈ big ∧ (u,v) ∈ g.directed ∧ (u ∈ small → v ∈ small) := by
    by_cases h : u ∈ roots
    · simp [sinks u h] at eq
    · obtain ⟨w,hw,he,hd,hs⟩ := edges u hu h
      cases Option.some.inj (he.symm.trans eq)
      exact ⟨hw,hd,hs⟩
  have support (domain : List Nat) (single : districts g domain = [domain]) (base : r ∈ domain)
      (contained : domain ⊆ big)
      (closed : ∀ u ∈ domain, ∀ v, next u = some v → v ∈ domain ∧ (u,v) ∈ g.directed) :
      ∃ model : GraphIdentification.BinaryDistrict (DistrictVertex domain) (DistrictEdge g domain),
        DistrictOnGraph model ∧
        (∀ v, model.next v = none ↔ v.val ∈ roots) ∧
        Set.range model.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} := by
    let model := graphBinaryDistrict g domain single ⟨r,List.mem_toFinset.mpr base⟩ next rank ordered closed
    have sink (v : DistrictVertex domain) : model.next v = none ↔ v.val ∈ roots := by
      have h : next v.val = none ↔ v.val ∈ roots := by
        constructor
        · intro eq
          by_contra no
          obtain ⟨_,_,contra,_⟩ := edges _ (contained (List.mem_toFinset.mp v.property)) no
          simp [eq] at contra
        · exact sinks _
      simpa [model,graphBinaryDistrict] using h
    have compatible : DistrictOnGraph model := by
      refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
      intro u v edge
      obtain ⟨j,hj,hv⟩ := Option.map_eq_some_iff.mp edge
      obtain ⟨member,parent⟩ := closed u (List.mem_toFinset.mp u.property) j hj
      have label := congrArg Subtype.val hv
      simp [member] at label
      simpa [← label] using parent
    refine ⟨model,compatible,sink,?_⟩
    unfold GraphIdentification.BinaryDistrict.observe
    rw [GraphIdentification.forestObservationRange _ _ _ _ _ _ model.connected]
    simp only [sink]
  obtain ⟨outer,co,so,ho⟩ := support big stage.connected (stage.nested (sub hr)) (fun _ h => h)
    (fun u hu v eq => ⟨(both u hu v eq).1,(both u hu v eq).2.1⟩)
  have nonempty : small ≠ [] := fun nil => by simpa [nil] using sub hr
  obtain ⟨inner,ci,si,hi⟩ := support small (stage.innerDistrict nonempty) (sub hr) stage.nested
    (fun u hu v eq => ⟨(both u (stage.nested hu) v eq).2.2 hu,(both u (stage.nested hu) v eq).2.1⟩)
  exact ⟨roots,hn,sub,paths,outer,inner,co,ci,so,si,ho,hi⟩

theorem reportedBinarySupports (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    ∃ roots : List Nat, roots ≠ [] ∧ roots ⊆ small ∧ PathsToOriginal g (minus vs x) y roots ∧
      ∃ (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
        (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
        Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
        Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} := by
  obtain ⟨roots,hn,sub,paths,outer,inner,_,_,_,_,ho,hi⟩ :=
    reportedBinaryRootModels g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  exact ⟨roots,hn,sub,paths,outer,inner,ho,hi⟩

/-- Structural support under the original treatment assignments, restricted
to the vertices of a reported district. -/
def DistrictInterventionFits {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (assigned : Nat → ZMod 2) (value : DistrictVertex vs → ZMod 2) : Prop :=
  ∃ z : DistrictEdge g vs → ZMod 2, ∀ v, value v = if v.val ∈ x then assigned v.val else
    (∑ u, if model.next u = some v then value u else 0) +
    ∑ e, z e * ((if model.left e = v then 1 else 0) - (if model.right e = v then 1 else 0))

/-- Cut incoming arrows to assigned vertices and evaluate the resulting
forest for a specified hidden assignment. -/
noncomputable def districtDoResponse {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (assigned : Nat → ZMod 2) (z : DistrictEdge g vs → ZMod 2) :=
  let next := fun u => (model.next u).filter (fun v => !x.contains v.val)
  let order := fun u v (h : next u = some v) => model.ordered u v (Option.filter_eq_some.mp h).1
  let bits := fun v : DistrictVertex vs => if v.val ∈ x then assigned v.val else
    ∑ e, z e * ((if model.left e = v then 1 else 0) - (if model.right e = v then 1 else 0))
  GraphIdentification.forestResponse next model.rank order bits

/-- The original intervention cuts incoming edges to treated vertices. A
private flip at an untreated district sink is realized by its local equation
and adds exactly that bit to the sink in the interventional response. -/
theorem districtDoRootFlip {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (assigned : Nat → ZMod 2) (z : DistrictEdge g vs → ZMod 2)
    (r : DistrictVertex vs) (sink : model.next r = none) (free : r.val ∉ x) (b : ZMod 2) :
    let next := fun u => (model.next u).filter (fun v => !x.contains v.val)
    let order := fun u v (h : next u = some v) => model.ordered u v (Option.filter_eq_some.mp h).1
    let bits := fun v : DistrictVertex vs => if v.val ∈ x then assigned v.val else
      (∑ e, z e * ((if model.left e = v then 1 else 0) - (if model.right e = v then 1 else 0))) +
        (if v = r then b else 0)
    GraphIdentification.forestResponse next model.rank order bits =
      fun v => districtDoResponse model x assigned z v + if v = r then b else 0 := by
  intro next order bits
  unfold districtDoResponse
  apply Eq.trans _ (GraphIdentification.forestSinkLocalFlip next model.rank order r
    (by simp [next, sink]) _ b)
  apply congrArg (GraphIdentification.forestResponse next model.rank order)
  funext v
  by_cases hv : v.val ∈ x
  · have ne : v ≠ r := fun h => free (h ▸ hv)
    simp [bits,hv,ne]
  · simp [bits,hv]

/-- Superposition for the intervened binary forest, jointly in assigned
treatment bits and hidden edge bits. -/
theorem districtDoResponseAdd {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (a b : Nat → ZMod 2) (s t : DistrictEdge g vs → ZMod 2) :
    districtDoResponse model x (a+b) (s+t) =
      districtDoResponse model x a s + districtDoResponse model x b t := by
  unfold districtDoResponse
  symm
  apply (GraphIdentification.forestSolution ..).mp
  intro v
  simp only [Pi.add_apply]
  conv_lhs =>
    congr
    · rw [GraphIdentification.forestResponse]
    · rw [GraphIdentification.forestResponse]
  simp only [ite_add_zero, Finset.sum_add_distrib, add_mul]
  by_cases hv : v.val ∈ x <;> simp [hv, Finset.sum_add_distrib, add_mul, ← ite_add_zero] <;> ring

/-- Under uniform hidden edge bits, changing treatment translates the full
response distribution, and also its image under any additive readout. -/
theorem districtDoTranslatedLaw {vs : List Nat} {g : ADMG} {W : Type*} [AddCommGroup W]
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (a delta : Nat → ZMod 2)
    (readout : (DistrictVertex vs → ZMod 2) →+ W) (w : W) :
    (Nat.card {z // readout (districtDoResponse model x (a+delta) z) =
      w + readout (districtDoResponse model x delta 0)} : ℚ) /
      Nat.card (DistrictEdge g vs → ZMod 2) =
    (Nat.card {z // readout (districtDoResponse model x a z) = w} : ℚ) /
      Nat.card (DistrictEdge g vs → ZMod 2) := by
  congr 2
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  have shift := districtDoResponseAdd model x a delta z 0
  rw [add_zero] at shift
  simp [shift]

/-- A parity readout that varies across hidden inputs has probability one
half under every fixed assignment for which both outputs occur. -/
theorem districtDoParityMass {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (a : Nat → ZMod 2)
    (parity : (DistrictVertex vs → ZMod 2) →+ ZMod 2)
    (both : Function.Surjective (fun z => parity (districtDoResponse model x a z)))
    (b : ZMod 2) :
    (Nat.card {z // parity (districtDoResponse model x a z) = b} : ℚ) /
      Nat.card (DistrictEdge g vs → ZMod 2) = 1/2 := by
  classical
  let f : (DistrictEdge g vs → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk'
    (fun z => parity (districtDoResponse model x 0 z)) (by
      intro s t
      simpa using congrArg parity (districtDoResponseAdd model x 0 0 s t))
  let c := parity (districtDoResponse model x a 0)
  have law z : parity (districtDoResponse model x a z) = f z + c := by
    simpa [f,c] using congrArg parity (districtDoResponseAdd model x 0 a z 0)
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨z,hz⟩ := both (w+c)
    exact ⟨z,add_right_cancel ((law z).symm.trans hz)⟩
  have fibers := Nat.card_congr (Equiv.subtypeEquivRight (fun z =>
    show parity (districtDoResponse model x a z) = b ↔ f z = b-c by
      rw [law,eq_sub_iff_add_eq]))
  rw [fibers, GraphIdentification.additiveObservationMass f (b-c) (onto _)]
  have count := Nat.card_congr (Equiv.ofBijective (fun w : Set.range f => w.val)
    ⟨Subtype.val_injective,fun w => ⟨⟨w,onto w⟩,rfl⟩⟩)
  rw [count, Nat.card_eq_fintype_card, ZMod.card]
  norm_num

theorem districtDoRange {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (assigned : Nat → ZMod 2) (value : DistrictVertex vs → ZMod 2) :
    DistrictInterventionFits model x assigned value ↔ value ∈ Set.range (districtDoResponse model x assigned) := by
  unfold DistrictInterventionFits Set.range
  change (∃ z, _) ↔ ∃ z, districtDoResponse model x assigned z = value
  apply exists_congr
  intro z
  unfold districtDoResponse
  rw [eq_comm, ← GraphIdentification.forestSolution]
  apply forall_congr'
  intro v
  by_cases fixed : v.val ∈ x <;> simp [Option.filter_eq_some,fixed]

theorem reportedRootInterventionWithSinks (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    ∃ roots : List Nat, roots ≠ [] ∧ roots ⊆ small ∧ PathsToOriginal g (minus vs x) y roots ∧
      ∃ (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
        (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
        DistrictOnGraph outer ∧ DistrictOnGraph inner ∧
        (∀ v, outer.next v = none ↔ v.val ∈ roots) ∧
        (∀ v, inner.next v = none ↔ v.val ∈ roots) ∧
        Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
        Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
        ∀ assigned : Nat → ZMod 2,
          (∃ val, DistrictInterventionFits outer x assigned val ∧
            (∑ v, if v.val ∈ roots then val v else 0) = 1) ∧
          (∀ val, DistrictInterventionFits inner x assigned val →
            (∑ v, if v.val ∈ roots then val v else 0) = 0) := by
  classical
  obtain ⟨roots,hn,sub,paths,outer,inner,co,ci,so,si,ho,hi⟩ :=
    reportedBinaryRootModels g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  obtain ⟨_,a,ha,hx⟩ := reportedOuterTreated g fuel vs y x p big small inside enough outcome untreated reported
  have free := reportedInnerUntreated g fuel vs y x p inside enough outcome untreated big small reported
  have nested := (reportedHedgeStage g fuel vs y x p inside enough big small reported).nested
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil roots hn
  let root : DistrictVertex big := ⟨r,List.mem_toFinset.mpr (nested (sub hr))⟩
  let fixed : Set (DistrictVertex big) := {v | v.val ∈ x}
  have hit : fixed.Nonempty := ⟨⟨a,List.mem_toFinset.mpr ha⟩,hx⟩
  refine ⟨roots,hn,sub,paths,outer,inner,co,ci,so,si,ho,hi,fun assigned => ?_⟩
  constructor
  · let val := fun v : DistrictVertex big => if v.val ∈ x then assigned v.val else
        if v = root then (1 : ZMod 2) else 0
    refine ⟨val,(GraphIdentification.forestInterventionSupport outer fixed hit
      (fun v => assigned v.val) val).mpr (fun v hv => if_pos hv),?_⟩
    have term (v : DistrictVertex big) : (if v.val ∈ roots then val v else 0) =
        (if v = root then 1 else 0) := by
      by_cases member : v.val ∈ roots
      · simp [val,member,(free _ (sub member)).2]
      · have ne : v ≠ root := fun eq => member (eq ▸ hr)
        simp [member,ne]
    simp_rw [term]
    simp
  · rintro val ⟨z,fit⟩
    have mem : val ∈ Set.range inner.observe := by
      refine ⟨z,((GraphIdentification.forestSolution inner.next inner.rank inner.ordered _ val).mp ?_).symm⟩
      intro v
      simpa [(free _ (List.mem_toFinset.mp v.property)).2] using fit v
    rwa [hi] at mem

theorem reportedRootIntervention (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    ∃ roots : List Nat, roots ≠ [] ∧ roots ⊆ small ∧ PathsToOriginal g (minus vs x) y roots ∧
      ∃ (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
        (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
        Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
        Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
        ∀ assigned : Nat → ZMod 2,
          (∃ val, DistrictInterventionFits outer x assigned val ∧
            (∑ v, if v.val ∈ roots then val v else 0) = 1) ∧
          (∀ val, DistrictInterventionFits inner x assigned val →
            (∑ v, if v.val ∈ roots then val v else 0) = 0) := by
  obtain ⟨roots,hn,sub,paths,outer,inner,_,_,_,_,ho,hi,contrast⟩ :=
    reportedRootInterventionWithSinks g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  exact ⟨roots,hn,sub,paths,outer,inner,ho,hi,contrast⟩

/-- Evaluate a parity channel on the actual untreated ancestors of the
queried outcomes. Its sources can include every reported root. -/
theorem originalOutcomeChannel (g : ADMG) (vs x y roots : List Nat)
    (inside : y ⊆ minus vs x) (paths : PathsToOriginal g (minus vs x) y roots)
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let domain := ancestors g (minus vs x) y
    roots ⊆ domain ∧ ∃ next : DistrictVertex domain → Option (DistrictVertex domain),
      (∀ u v, next u = some v → (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x) ∧
      ∀ source : DistrictVertex domain → ZMod 2, ∃ val : DistrictVertex domain → ZMod 2,
        (∀ v, val v = (∑ u, if next u = some v then val u else 0) + source v) ∧
        (∑ v, if v.val ∈ y then val v else 0) = ∑ v, source v := by
  classical
  intro domain
  have inDomain : roots ⊆ domain := by
    intro r hr
    obtain ⟨t,ht,path⟩ := paths r hr
    exact ancestorSearchComplete _ _ _ inside ht path
  have step (u : DistrictVertex domain) (nonTarget : u.val ∉ y) :
      ∃ v : DistrictVertex domain, (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x := by
    obtain ⟨t,ht,path⟩ := ancestorSearchSound g (minus vs x) y inside u (List.mem_toFinset.mp u.property)
    rcases path.cases_head with eq | ⟨w,edge,tail⟩
    · exact (nonTarget (eq ▸ ht)).elim
    · have found := ancestorSearchComplete _ _ _ inside ht tail
      exact ⟨⟨w,List.mem_toFinset.mpr found⟩,edge.2.2,by simpa using (List.mem_filter.mp edge.1).2,
        by simpa using (List.mem_filter.mp edge.2.1).2⟩
  let next := fun u : DistrictVertex domain => if h : u.val ∈ y then none else some (step u h).choose
  have follows (u v : DistrictVertex domain) (eq : next u = some v) :
      (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x := by
    by_cases h : u.val ∈ y
    · simp [next,h] at eq
    · have ident : (step u h).choose = v := by simpa [next,h] using eq
      exact ident ▸ (step u h).choose_spec
  let order := fun u v h => ordered _ _ (follows u v h).1
  refine ⟨inDomain,next,follows,fun source => ?_⟩
  let val := GraphIdentification.forestResponse next (fun v => rank v.val) order source
  have eqs := (GraphIdentification.forestSolution next _ order source val).mpr rfl
  have parity := GraphIdentification.forestRootParity (E := Empty) next Empty.elim Empty.elim Empty.elim val source
    (fun v => by simpa using eqs v)
  have sinks (u : DistrictVertex domain) : next u = none ↔ u.val ∈ y := by
    by_cases h : u.val ∈ y <;> simp [next,h]
  exact ⟨val,eqs,by simpa only [sinks] using parity⟩

/-- Inject each root's forest bit into the routing coordinate with the same
original label. All other coordinates receive zero. -/
def rootInput {forest domain : List Nat} (roots : List Nat)
    (bits : DistrictVertex forest → ZMod 2) (v : DistrictVertex domain) : ZMod 2 :=
  ∑ u, if u.val ∈ roots ∧ u.val = v.val then bits u else 0

theorem rootInputSum {forest domain : List Nat} (roots : List Nat) (sub : roots ⊆ domain)
    (bits : DistrictVertex forest → ZMod 2) :
    ∑ v : DistrictVertex domain, rootInput roots bits v =
      ∑ u, if u.val ∈ roots then bits u else 0 := by
  classical
  unfold rootInput
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u.val ∈ roots
  · let w : DistrictVertex domain := ⟨u.val,List.mem_toFinset.mpr (sub h)⟩
    have same (v : DistrictVertex domain) : u.val = v.val ↔ w = v := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [h,same]
  · simp [h]

/-- Both district models feed their bits through one system of equations on
untreated original edges. The two intervention supports disagree on an event
involving only the queried outcomes' routing coordinates. -/
theorem reportedOutcomeParity (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let D := DistrictVertex (ancestors g (minus vs x) y)
    ∃ (roots : List Nat) (next : D → Option D)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
      roots ⊆ small ∧ (∀ u v, next u = some v → (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x) ∧
      Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
      Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
      ∀ assigned : Nat → ZMod 2,
        (∃ (bits : DistrictVertex big → ZMod 2) (val : D → ZMod 2), DistrictInterventionFits outer x assigned bits ∧
          (∀ v : D, val v = (∑ u, if next u = some v then val u else 0) + rootInput roots bits v) ∧
          (∑ v : D, if v.val ∈ y then val v else 0) = 1) ∧
        (∀ (bits : DistrictVertex small → ZMod 2) (val : D → ZMod 2), DistrictInterventionFits inner x assigned bits →
          (∀ v : D, val v = (∑ u, if next u = some v then val u else 0) + rootInput roots bits v) →
          (∑ v : D, if v.val ∈ y then val v else 0) = 0) := by
  classical
  intro D
  obtain ⟨r,_,inSmall,paths,outer,inner,ho,hi,contrast⟩ :=
    reportedRootIntervention g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  obtain ⟨sub,next,edges,channel⟩ := originalOutcomeChannel g vs x y r untreated paths rank ordered
  refine ⟨r,next,outer,inner,inSmall,edges,ho,hi,fun assigned => ?_⟩
  obtain ⟨⟨bits,fit,odd⟩,even⟩ := contrast assigned
  obtain ⟨val,eqs,parity⟩ := channel (rootInput r bits)
  refine ⟨⟨bits,val,fit,eqs,parity.trans ((rootInputSum r sub bits).trans odd)⟩,?_⟩
  intro b w fits eqsW
  obtain ⟨v,eqsV,parityV⟩ := channel (rootInput r b)
  let order := fun i j h => ordered _ _ (edges i j h).1
  have unique := GraphIdentification.forestSolution next (fun i => rank i.val) order (rootInput r b)
  have eq : w = v := ((unique w).mp eqsW).trans ((unique v).mp eqsV).symm
  exact eq ▸ parityV.trans ((rootInputSum r sub b).trans (even b fits))

/-- Fill vertices outside a district with independent private bits to put
the model on the original observation space. Unused bits are harmless. -/
noncomputable def fullDistrictObservation {vs forest : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest)) :
    ((DistrictEdge g forest → ZMod 2) × (DistrictVertex vs → ZMod 2)) →+
      (DistrictVertex vs → ZMod 2) := by
  let obs := fun (z : (DistrictEdge g forest → ZMod 2) × (DistrictVertex vs → ZMod 2))
    (v : DistrictVertex vs) => if h : v.val ∈ forest.toFinset then model.observe z.1 ⟨v.val,h⟩ else z.2 v
  apply AddMonoidHom.mk' obs
  intro a b
  funext v
  by_cases h : v.val ∈ forest <;> simp [obs,h]

theorem fullDistrictSupport {vs forest roots : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest))
    (sub : forest ⊆ vs) (inside : roots ⊆ forest)
    (support : Set.range model.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0}) :
    Set.range (fullDistrictObservation (vs := vs) model) =
      {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} := by
  classical
  ext w
  let restrict := fun u : DistrictVertex forest => w ⟨u.val,List.mem_toFinset.mpr (sub (List.mem_toFinset.mp u.property))⟩
  have liftValue (v : DistrictVertex vs) : rootInput roots restrict v =
      (if v.val ∈ roots then w v else 0) := by
    unfold rootInput
    by_cases h : v.val ∈ roots
    · let u : DistrictVertex forest := ⟨v.val,List.mem_toFinset.mpr (inside h)⟩
      have equiv (a : DistrictVertex forest) : (a.val ∈ roots ∧ a.val = v.val) ↔ a = u := by
        constructor
        · intro ha; exact Subtype.ext ha.2
        · rintro rfl; exact ⟨h,rfl⟩
      simp [equiv,h,restrict,u]
    · have no (a : DistrictVertex forest) : ¬(a.val ∈ roots ∧ a.val = v.val) :=
        fun ha => h (ha.2 ▸ ha.1)
      simp [no,h]
  have parity := rootInputSum (domain := vs) roots (inside.trans sub) restrict
  simp_rw [liftValue] at parity
  change (∃ z, fullDistrictObservation model z = w) ↔ _ = 0
  rw [parity]
  change _ ↔ restrict ∈ {z | (∑ v, if v.val ∈ roots then z v else 0) = 0}
  rw [← support]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z.1,funext fun u => ?_⟩
    let v : DistrictVertex vs := ⟨u.val,List.mem_toFinset.mpr (sub (List.mem_toFinset.mp u.property))⟩
    simpa [fullDistrictObservation,v,List.mem_toFinset.mp u.property,restrict] using congrFun hz v
  · rintro ⟨z,hz⟩
    refine ⟨(z,w),funext fun v => ?_⟩
    by_cases h : v.val ∈ forest.toFinset
    · simpa [fullDistrictObservation,List.mem_toFinset.mp h,restrict] using congrFun hz ⟨v.val,h⟩
    · have hn : v.val ∉ forest := fun hv => h (List.mem_toFinset.mpr hv)
      simp [fullDistrictObservation,hn]

/-- Joint observational mass with any shared deterministic routing map. -/
theorem fullDistrictLaw {vs big small roots : List Nat} {g : ADMG} {R : Type*}
    (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
    (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small))
    (contained : big ⊆ vs) (nested : small ⊆ big) (inside : roots ⊆ small)
    (ho : Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0})
    (hi : Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0})
    (route : (DistrictVertex vs → ZMod 2) → R) (w : DistrictVertex vs → ZMod 2) (r : R) :
    let f := fullDistrictObservation (vs := vs) outer
    let k := fullDistrictObservation (vs := vs) inner
    (Nat.card {z // (f z,route (f z)) = (w,r)} : ℚ) / Nat.card ((DistrictEdge g big → ZMod 2) × (DistrictVertex vs → ZMod 2)) =
    (Nat.card {z // (k z,route (k z)) = (w,r)} : ℚ) / Nat.card ((DistrictEdge g small → ZMod 2) × (DistrictVertex vs → ZMod 2)) := by
  classical
  intro f k
  apply GraphIdentification.augmentedObservationLaw f k route route _ (fun _ _ => rfl)
  intro v
  have same : Set.range f = Set.range k :=
    (fullDistrictSupport outer contained (inside.trans nested) ho).trans
      (fullDistrictSupport inner (nested.trans contained) inside hi).symm
  by_cases h : v ∈ Set.range f
  · rw [GraphIdentification.additiveObservationMass f v h,
      GraphIdentification.additiveObservationMass k v (same ▸ h),same]
  · haveI : IsEmpty {z // f z = v} := ⟨fun z => h ⟨z.val,z.property⟩⟩
    have hk : v ∉ Set.range k := same ▸ h
    haveI : IsEmpty {z // k z = v} := ⟨fun z => hk ⟨z.val,z.property⟩⟩
    simp


private noncomputable def outcomeReadout {forest domain : List Nat}
    (roots y : List Nat) (next : DistrictVertex domain → Option (DistrictVertex domain))
    (rank : DistrictVertex domain → Nat) (order : ∀ u v, next u = some v → rank u < rank v) :
    (DistrictVertex forest → ZMod 2) →+ ZMod 2 := by
  let route := fun (b : DistrictVertex forest → ZMod 2) =>
    GraphIdentification.forestResponse next rank order (rootInput roots b)
  refine AddMonoidHom.mk' (fun b => ∑ v, if v.val ∈ y then route b v else 0) ?_
  intro a b
  have add : route (a+b) = route a + route b := by
    symm
    apply (GraphIdentification.forestSolution ..).mp
    intro v
    change route a v + route b v = _
    have eqn (z) := (GraphIdentification.forestSolution next rank order (rootInput roots z)
      (route z)).mpr rfl v
    rw [eqn a, eqn b]
    simp [rootInput, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
    abel
  simp [add, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]

private theorem parityMassOfZeroWitness {vs : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex vs) (DistrictEdge g vs))
    (x : List Nat) (q : (DistrictVertex vs → ZMod 2) →+ ZMod 2)
    (odd : ∃ z, q (districtDoResponse model x 0 z) = 1) (a : Nat → ZMod 2) :
    (Nat.card {z // q (districtDoResponse model x a z) = 1} : ℚ) /
      Nat.card (DistrictEdge g vs → ZMod 2) = 1/2 := by
  have zero := districtDoResponseAdd model x 0 0 0 0
  simp only [add_zero] at zero
  have hz : districtDoResponse model x 0 0 = 0 := by
    exact add_left_cancel (show districtDoResponse model x 0 0 + districtDoResponse model x 0 0 =
      districtDoResponse model x 0 0 + 0 by rw [← zero,add_zero])
  have onto : Function.Surjective (fun z => q (districtDoResponse model x 0 z)) := by
    intro b
    fin_cases b
    · exact ⟨0,by simp [hz]⟩
    · exact odd
  apply districtDoParityMass
  intro b
  obtain ⟨z,h⟩ := onto (b-q (districtDoResponse model x a 0))
  refine ⟨z,?_⟩
  have tr := congrArg q (districtDoResponseAdd model x 0 a z 0)
  simpa [h] using tr

/-- With uniform hidden bits the distinguishing outcome event has probability one half in the larger model and probability zero in the smaller model. -/
theorem reportedExactOutcomeProbability (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let D := DistrictVertex (ancestors g (minus vs x) y)
    ∃ (roots : List Nat) (next : D → Option D)
      (order : ∀ u v, next u = some v → rank u.val < rank v.val)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
      Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
      Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
      (∀ (route : (DistrictVertex vs → ZMod 2) → D → ZMod 2) w r,
        let f := fullDistrictObservation (vs := vs) outer
        let k := fullDistrictObservation (vs := vs) inner
        (Nat.card {z // (f z,route (f z)) = (w,r)} : ℚ) /
          Nat.card ((DistrictEdge g big → ZMod 2) × (DistrictVertex vs → ZMod 2)) =
        (Nat.card {z // (k z,route (k z)) = (w,r)} : ℚ) /
          Nat.card ((DistrictEdge g small → ZMod 2) × (DistrictVertex vs → ZMod 2))) ∧
      ∀ assigned : Nat → ZMod 2,
        let odd := fun (src : D → ZMod 2) => (∑ v : D, if v.val ∈ y then
          GraphIdentification.forestResponse next (fun u => rank u.val) order src v else 0) = 1
        (Nat.card {z // odd (rootInput roots (districtDoResponse outer x assigned z))} : ℚ) /
          Nat.card (DistrictEdge g big → ZMod 2) = 1/2 ∧
        (Nat.card {z // odd (rootInput roots (districtDoResponse inner x assigned z))} : ℚ) /
          Nat.card (DistrictEdge g small → ZMod 2) = 0 := by
  classical
  intro D
  obtain ⟨roots,next,outer,inner,inSmall,edges,ho,hi,contrast⟩ :=
    reportedOutcomeParity g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  let order := fun u v h => ordered _ _ (edges u v h).1
  have contained := (reportedOuterTreated g fuel vs y x p big small inside enough outcome untreated reported).1
  have nested := (reportedHedgeStage g fuel vs y x p inside enough big small reported).nested
  refine ⟨roots,next,order,outer,inner,ho,hi,
    fullDistrictLaw outer inner contained nested inSmall ho hi,fun assigned => ?_⟩
  intro odd
  let q := outcomeReadout (forest := big) roots y next (fun u => rank u.val) order
  obtain ⟨⟨bits,val,fit,eqs,parity⟩,_⟩ := contrast 0
  obtain ⟨z,rfl⟩ := (districtDoRange outer x 0 bits).mp fit
  have same := (GraphIdentification.forestSolution next _ order _ val).mp eqs
  have witness : q (districtDoResponse outer x 0 z) = 1 := by
    change (∑ v : D, if v.val ∈ y then _ else 0) = 1
    simpa only [same] using parity
  have even := (contrast assigned).2
  haveI : IsEmpty {z // odd (rootInput roots (districtDoResponse inner x assigned z))} := ⟨fun z => by
    let b := districtDoResponse inner x assigned z.val
    have fitB := (districtDoRange inner x assigned b).mpr ⟨z.val,rfl⟩
    have eqB := (GraphIdentification.forestSolution next _ order (rootInput roots b) _).mpr rfl
    exact zero_ne_one ((even b _ fitB eqB).symm.trans z.property)⟩
  constructor
  · exact parityMassOfZeroWitness outer x q ⟨z,witness⟩ assigned
  · rw [Nat.card_of_isEmpty]; simp

/-- With uniform hidden bits the distinguishing outcome event has positive
probability in the larger model and probability zero in the smaller model. -/
theorem reportedOutcomeProbability (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let D := DistrictVertex (ancestors g (minus vs x) y)
    ∃ (roots : List Nat) (next : D → Option D)
      (order : ∀ u v, next u = some v → rank u.val < rank v.val)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
      Set.range outer.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
      Set.range inner.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0} ∧
      (∀ (route : (DistrictVertex vs → ZMod 2) → D → ZMod 2) w r,
        let f := fullDistrictObservation (vs := vs) outer
        let k := fullDistrictObservation (vs := vs) inner
        (Nat.card {z // (f z,route (f z)) = (w,r)} : ℚ) /
          Nat.card ((DistrictEdge g big → ZMod 2) × (DistrictVertex vs → ZMod 2)) =
        (Nat.card {z // (k z,route (k z)) = (w,r)} : ℚ) /
          Nat.card ((DistrictEdge g small → ZMod 2) × (DistrictVertex vs → ZMod 2))) ∧
      ∀ assigned : Nat → ZMod 2,
        let odd := fun (src : D → ZMod 2) => (∑ v : D, if v.val ∈ y then
          GraphIdentification.forestResponse next (fun u => rank u.val) order src v else 0) = 1
        0 < (Nat.card {z // odd (rootInput roots (districtDoResponse outer x assigned z))} : ℚ) /
          Nat.card (DistrictEdge g big → ZMod 2) ∧
        (Nat.card {z // odd (rootInput roots (districtDoResponse inner x assigned z))} : ℚ) /
          Nat.card (DistrictEdge g small → ZMod 2) = 0 := by
  obtain ⟨roots,next,order,outer,inner,ho,hi,laws,contrast⟩ :=
    reportedExactOutcomeProbability g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  refine ⟨roots,next,order,outer,inner,ho,hi,laws,fun assigned => ?_⟩
  obtain ⟨half,zero⟩ := contrast assigned
  exact ⟨half.symm ▸ (by norm_num : (0 : ℚ) < 1/2),zero⟩

/-- For the witnesses returned by a hedge, even access to the complete
joint mass table (including a common deterministic routing of its bits)
cannot recover the intervention event probability in both models. -/
theorem reportedLawCannotRecover (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let D := DistrictVertex (ancestors g (minus vs x) y)
    let W := DistrictVertex vs → ZMod 2
    ∃ (roots : List Nat) (next : D → Option D)
      (order : ∀ u v, next u = some v → rank u.val < rank v.val)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
      ∀ (route : W → D → ZMod 2) (assigned : Nat → ZMod 2),
      let f := fullDistrictObservation (vs := vs) outer
      let k := fullDistrictObservation (vs := vs) inner
      let lawOuter := fun (w : W) (r : D → ZMod 2) =>
        (Nat.card {z // (f z,route (f z)) = (w,r)} : ℚ) /
          Nat.card ((DistrictEdge g big → ZMod 2) × W)
      let lawInner := fun (w : W) (r : D → ZMod 2) =>
        (Nat.card {z // (k z,route (k z)) = (w,r)} : ℚ) /
          Nat.card ((DistrictEdge g small → ZMod 2) × W)
      let odd := fun (src : D → ZMod 2) => (∑ v : D, if v.val ∈ y then
        GraphIdentification.forestResponse next (fun u => rank u.val) order src v else 0) = 1
      ¬ ∃ F : (W → (D → ZMod 2) → ℚ) → ℚ,
        F lawOuter = (Nat.card {z // odd (rootInput roots (districtDoResponse outer x assigned z))} : ℚ) /
          Nat.card (DistrictEdge g big → ZMod 2) ∧
        F lawInner = (Nat.card {z // odd (rootInput roots (districtDoResponse inner x assigned z))} : ℚ) /
          Nat.card (DistrictEdge g small → ZMod 2) := by
  intro D W
  obtain ⟨roots,next,order,outer,inner,_,_,laws,contrast⟩ :=
    reportedOutcomeProbability g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  refine ⟨roots,next,order,outer,inner,?_⟩
  intro route assigned f k lawOuter lawInner odd
  have common : lawOuter = lawInner := funext fun w => funext fun r => laws route w r
  obtain ⟨positive,zero⟩ := contrast assigned
  rintro ⟨F,hOuter,hInner⟩
  rw [common,hInner,zero] at hOuter
  exact (ne_of_gt positive) hOuter.symm

theorem reportedInnerNonempty (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ minus vs x) (big : List Nat) :
    identify g fuel vs y x p ≠ .error (.hedge big []) := by
  intro reported
  obtain ⟨t,hn,sub,_⟩ := reportedCommonTargets g fuel vs y x p inside enough outcome untreated big [] reported
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil t hn
  exact List.not_mem_nil (sub hi)

theorem identifyAvoidsExhaustion (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel) :
    identify g fuel vs y x p ≠ .error .exhausted :=
  identifyOnlyHedge g fuel vs y x p .exhausted (by intro a b h; cases h) inside enough

/-- Start the ID algorithm at the observed joint distribution with its proven recursion bound. -/
def identifyQuery (g : ADMG) (vs y x : List Nat) : Except Failure Expr :=
  identify g (recursionRank vs x + 1) vs y x .joint

theorem identifyQueryResult {K H U : Type*} [Fintype K] [Fintype H] [Fintype U] [DecidableEq H]
    (g : ADMG) (original : List Nat) (defaultState : U)
    (w : H → U → ℝ) (weights : ∀ j, ∑ u, w j u = 1) (nonnegW : ∀ j u, 0 ≤ w j u)
    (f : Nat → (H → U) → (Nat → K) → ℝ)
    (child : H → Nat → Prop)
    (shared : ∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected)
    (depends : ∀ i ∈ original, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a)
    (earlier : ∀ j i, (j,i) ∈ g.directed → j < i)
    (locality : ∀ h i j, i ≠ j → (j,i) ∉ g.directed → ∀ a x,
      f i h (Function.update a j x) = f i h a)
    (norm : ∀ i ∈ original, ∀ h a, ∑ x, f i h (Function.update a i x) = 1)
    (nonnegF : ∀ i ∈ original, ∀ h a, 0 ≤ f i h a)
    (overlap : ∀ a, 0 < ∑ h : H → U, (∏ j, w j (h j)) * (original.map (fun i => f i h a)).prod)
    (p : (Nat → K) → ℝ) (y x : List Nat) (order : original.Pairwise (· < ·))
    (treated : x ⊆ original) (outcome : y ≠ []) (inside : y ⊆ minus original x)
    (observed : ∀ a, p a = ∑ h : H → U, (∏ j, w j (h j)) * (original.map (fun i => f i h a)).prod) :
    match identifyQuery g original y x with
    | .ok formula => ∀ z, formula.eval p z = sumCoordinates (minus (minus original x) y)
        (fun a => ∑ h : H → U, (∏ j, w j (h j)) * ((minus original x).map (fun i => f i h a)).prod) z
    | .error (.hedge big small) => HedgeStage g big small ∧ small ≠ [] ∧
        ∃ v ∈ big, v ∈ x
    | .error _ => False := by
  unfold identifyQuery
  let fuel := recursionRank original x + 1
  have bound : recursionRank original x < fuel := Nat.lt_succ_self _
  cases result : identify g fuel original y x .joint with
  | ok formula =>
    exact identifySound g original defaultState w weights nonnegW f child shared depends earlier locality
      norm nonnegF overlap p fuel original y x .joint formula (fun _ h => h) order inside
      (fun a => by simpa only [Expr.eval] using observed a) result
  | error err =>
    cases err with
    | hedge big small =>
      refine ⟨reportedHedgeStage g fuel original y x .joint treated bound big small result, ?_, ?_⟩
      · intro eq
        subst small
        exact reportedInnerNonempty g fuel original y x .joint treated bound outcome inside big result
      · exact (reportedOuterTreated g fuel original y x .joint big small treated bound outcome inside result).2
    | exhausted => exact identifyAvoidsExhaustion g fuel original y x .joint treated bound result
    | missingDistrict =>
      exact identifyOnlyHedge g fuel original y x .joint .missingDistrict
        (by intro a b eq; cases eq) treated bound result

theorem hedgeWitnessZeroCell {vs forest roots : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest))
    (sub : forest ⊆ vs) (inside : roots ⊆ forest) (nonempty : roots ≠ [])
    (support : Set.range model.observe = {z | (∑ v, if v.val ∈ roots then z v else 0) = 0}) :
    ∃ w : DistrictVertex vs → ZMod 2,
      (Nat.card {z // fullDistrictObservation (vs := vs) model z = w} : ℚ) /
        Nat.card ((DistrictEdge g forest → ZMod 2) × (DistrictVertex vs → ZMod 2)) = 0 := by
  classical
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil roots nonempty
  let root : DistrictVertex vs := ⟨v,List.mem_toFinset.mpr (sub (inside hv))⟩
  let w := fun i : DistrictVertex vs => if i = root then (1 : ZMod 2) else 0
  have odd : (∑ i : DistrictVertex vs, if i.val ∈ roots then w i else 0) = 1 := by
    rw [Finset.sum_eq_single root]
    · simp [w,root,hv]
    · intro i _ ne
      simp [w,ne]
    · simp
  have missing : w ∉ Set.range (fullDistrictObservation (vs := vs) model) := by
    rw [fullDistrictSupport model sub inside support]
    change ¬(∑ i : DistrictVertex vs, if i.val ∈ roots then w i else 0) = 0
    rw [odd]; decide
  haveI : IsEmpty {z // fullDistrictObservation (vs := vs) model z = w} := ⟨fun z => missing ⟨z.val,z.property⟩⟩
  exact ⟨w,by simp⟩

/-- U is a common cause of A and Y. B is an independent fair outcome disturbance. -/
private def bowOutcome (alternative treatment u b : Bool) : Bool :=
  if alternative && (treatment != u) then true else b

theorem positiveBowNonidentification :
    let observational := fun (alt a y : Bool) =>
      (Finset.univ.filter (fun ub : Bool × Bool =>
        ub.1 = a ∧ bowOutcome alt ub.1 ub.1 ub.2 = y)).card
    let treated := fun (alt a : Bool) =>
      (Finset.univ.filter (fun ub : Bool × Bool => bowOutcome alt a ub.1 ub.2)).card
    (∀ a y, observational false a y = 1 ∧ observational true a y = 1) ∧
    (∀ a, treated false a = 2 ∧ treated true a = 3) ∧
    ¬ ∃ F : (Bool → Bool → Nat) → Nat,
      F (observational false) = treated false true ∧ F (observational true) = treated true true := by
  intro observational treated
  have obs : ∀ a y, observational false a y = 1 ∧ observational true a y = 1 := by decide
  have intervention : ∀ a, treated false a = 2 ∧ treated true a = 3 := by decide
  refine ⟨obs,intervention,?_⟩
  have same := funext fun a => funext fun y => (obs a y).1.trans (obs a y).2.symm
  rintro ⟨F,h₀,h₁⟩
  rw [same,h₁] at h₀
  have := intervention true
  omega

/-- Each pair gives the probability of the next bit being one given
respectively zero and one at its parent. -/
private def chainMean : List (ℚ × ℚ) → ℚ → ℚ
  | [], q => q
  | k :: ks, q => chainMean ks ((1-q)*k.1 + q*k.2)

private def chainMass : List (ℚ × ℚ) → Bool → List Bool → ℚ
  | [], _, [] => 1
  | k :: ks, parent, bit :: rest =>
    let q := if parent then k.2 else k.1
    (if bit then q else 1-q) * chainMass ks bit rest
  | _, _, _ => 0

/-- Propagate the full-support bow witnesses to a downstream binary
outcome along any finite chain of informative positive transitions. -/
theorem positiveBowChain (ks : List (ℚ × ℚ))
    (valid : ∀ k ∈ ks, 0 < k.1 ∧ k.1 < 1 ∧ 0 < k.2 ∧ k.2 < 1 ∧ k.1 ≠ k.2) :
    let law := fun (alt a y : Bool) (bits : List Bool) =>
      ((Finset.univ.filter (fun ub : Bool × Bool =>
        ub.1 = a ∧ bowOutcome alt ub.1 ub.1 ub.2 = y)).card : ℚ) / 4 * chainMass ks y bits
    law false = law true ∧
    (∀ a y bits, bits.length = ks.length → 0 < law false a y bits) ∧
    chainMean ks (3/4) - chainMean ks (1/2) =
      (ks.map (fun k => k.2-k.1)).prod / 4 ∧
    chainMean ks (3/4) ≠ chainMean ks (1/2) := by
  intro law
  have cell := positiveBowNonidentification.1
  have posMass (bits : List Bool) (y : Bool) (len : bits.length = ks.length) :
      0 < chainMass ks y bits := by
    induction ks generalizing bits y with
    | nil => cases bits <;> simp_all [chainMass]
    | cons k ks ih =>
      cases bits with
      | nil => simp at len
      | cons bit bits =>
        have bounds := valid k (by simp)
        have tail := ih (fun j hj => valid j (by simp [hj])) bits bit (by simpa using len)
        cases y <;> cases bit <;> simp only [chainMass, Bool.false_eq_true, if_false, if_true] <;>
          apply mul_pos _ tail <;> linarith [bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1]
  have gap (u v : ℚ) : chainMean ks u - chainMean ks v =
      (ks.map (fun k => k.2-k.1)).prod * (u-v) := by
    clear posMass law valid
    induction ks generalizing u v with
    | nil => simp [chainMean]
    | cons k ks ih =>
      simp only [chainMean, List.map_cons, List.prod_cons]
      rw [ih]
      ring
  have nz : (ks.map (fun k => k.2-k.1)).prod ≠ 0 := by
    apply List.prod_ne_zero
    simp only [List.mem_map, not_exists, not_and]
    exact fun k hk => sub_ne_zero.mpr (valid k hk).2.2.2.2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a y bits
    simp only [law, (cell a y).1, (cell a y).2]
  · intro a y bits len
    simp only [law, (cell a y).1, Nat.cast_one]
    exact mul_pos (by norm_num) (posMass bits y len)
  · rw [gap]; ring
  · apply sub_ne_zero.mp
    rw [gap]
    exact mul_ne_zero nz (by norm_num)

/-- A bow model with positive treatment and outcome kernels in every latent
stratum. The observed law is uniform for every t, while both the conditional
and marginal causal risk differences vary with t. -/
theorem overlappingBowEffects (t : ℝ) (lo : -(2/3 : ℝ) < t) (hi : t < 2/3) :
    let mass := fun (a u : Bool) => if a = u then (3/8 : ℝ) else 1/8
    let risk := fun (a u : Bool) => (1/2 : ℝ) +
      t*((if a then 3/4 else 1/4) - (if u then 1 else 0))
    (∀ a u, 0 < mass a u ∧ 0 < risk a u ∧ risk a u < 1) ∧
    (∀ a y : Bool, (∑ u : Bool, mass a u * (if y then risk a u else 1-risk a u)) = 1/4) ∧
    (∀ u, risk true u - risk false u = t/2) ∧
    (∑ u : Bool, (risk true u-risk false u)/2) = t/2 := by
  intro mass risk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a u
    cases a <;> cases u <;> norm_num [mass,risk] <;> constructor <;> linarith
  · intro a y
    cases a <;> cases y <;> norm_num [Fintype.sum_bool,mass,risk] <;> ring
  · intro u
    cases u <;> norm_num [risk] <;> ring
  · norm_num [Fintype.sum_bool,risk] <;> ring

/-- Converse for the same assignment law and observed table. With a
common additive risk effect, positive outcome kernels force the open
interval attained above. -/
theorem overlappingBowBounds (r₀ r₁ d : ℝ)
    (control : 3/4*r₀ + 1/4*r₁ = 1/2)
    (treated : 1/4*(r₀+d) + 3/4*(r₁+d) = 1/2)
    (positive : 0 < r₁) (belowOne : r₁ < 1) :
    -(1/3 : ℝ) < d ∧ d < 1/3 := by
  constructor <;> linarith

/-- Symmetric assignment probabilities 1-p and p in equally common hidden
strata. With uniform observed cells and a common risk difference, these
are the sharp bounds when all four conditional risks are interior. -/
theorem symmetricBowIdentifiedSet (p d : ℝ) (hp : 1/2 < p) (overlap : p < 1) :
    (∃ r s : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧ s < 1 ∧
      0 < r+d ∧ r+d < 1 ∧ 0 < s+d ∧ s+d < 1 ∧
      p*r + (1-p)*s = 1/2 ∧ (1-p)*(r+d) + p*(s+d) = 1/2) ↔
    |d| < (2*p-1)/(2*p) := by
  have pos : 0 < 2*p-1 := by linarith
  have denom : 0 < 2*p := by linarith
  rw [abs_lt, ← neg_div, lt_div_iff₀ denom, div_lt_iff₀ denom]
  constructor
  · rintro ⟨r,s,_,_,hs,hs',_,_,_,_,hc,ht⟩
    have identity : 2*p*d = (2*p-1)*(1-2*s) := by
      linear_combination (2*p-2)*hc + (2*p)*ht
    constructor <;> nlinarith [mul_pos pos hs, mul_pos pos (sub_pos.mpr hs')]
  · rintro ⟨lower, upper⟩
    let b := d/(2*p-1)
    have eqn : (2*p-1)*b = d := by dsimp [b]; field_simp
    rw [← eqn] at lower upper
    have a : -(1/2 : ℝ) < p*b := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (show p*b+1/2 ≤ 0 by linarith)]
    have z : p*b < 1/2 := by
      by_contra! h
      nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
    have mid : -(1/2 : ℝ) < (1-p)*b ∧ (1-p)*b < 1/2 := by
      by_cases hb : 0 ≤ b
      · constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr overlap.le) hb, mul_nonneg pos.le hb]
      · constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr overlap.le) (le_of_not_ge hb),
            mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_ge hb)]
    refine ⟨1/2+(1-p)*b, 1/2-p*b, ?_⟩
    rw [← eqn]
    refine ⟨by linarith [mid.1], by linarith [mid.2], by linarith, by linarith,
      by nlinarith, by nlinarith, by nlinarith [mid.2], by nlinarith [mid.1], by ring, by ring⟩

/-- Allow separate effects in the hidden strata. The marginal risk
difference has the same sharp range as under a common additive effect. -/
theorem heterogeneousBowIdentifiedSet (p d : ℝ) (hp : 1/2 < p) (overlap : p < 1) :
    (∃ r s t u : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧ s < 1 ∧
      0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      p*r + (1-p)*s = 1/2 ∧ (1-p)*t + p*u = 1/2 ∧
      d = (t+u-r-s)/2) ↔ |d| < (2*p-1)/(2*p) := by
  constructor
  · rintro ⟨r,s,t,u,_,_,hs,hs',ht,ht',_,_,hc,hy,hd⟩
    have identity : 2*p*d = (2*p-1)*(t-s) := by
      linear_combination 2*p*hd + hy - hc
    have pos : 0 < 2*p-1 := by linarith
    have denom : 0 < 2*p := by linarith
    rw [abs_lt, ← neg_div, lt_div_iff₀ denom, div_lt_iff₀ denom]
    constructor <;> nlinarith [mul_pos pos (show 0 < 1+t-s by linarith),
      mul_pos pos (show 0 < 1-t+s by linarith)]
  · intro bound
    obtain ⟨r,s,hr,hr',hs,hs',ht,ht',hu,hu',hc,hy⟩ :=
      (symmetricBowIdentifiedSet p d hp overlap).mpr bound
    exact ⟨r,s,r+d,s+d,hr,hr',hs,hs',ht,ht',hu,hu',hc,hy,by ring⟩

/-- Two bow models from the worked example. Even with n independent
observations, an estimator's expected absolute error is at least 1/8
in at least one of the two models. -/
theorem bowSampleError (n : ℕ) (estimate : (Fin n → Bool × Bool) → ℝ) :
    let mass := fun (_ : Fin n → Bool × Bool) =>
      (Fintype.card (Fin n → Bool × Bool) : ℝ)⁻¹
    1/8 ≤ max (∑ s, mass s * |estimate s|) (∑ s, mass s * |estimate s - 1/4|) := by
  intro mass
  have bound (s : Fin n → Bool × Bool) : (1/4 : ℝ) ≤ |estimate s| + |estimate s - 1/4| := by
    calc
      (1/4 : ℝ) = |estimate s - (estimate s - 1/4)| := by rw [sub_sub_cancel, abs_of_pos (by norm_num)]
      _ ≤ _ := abs_sub _ _
  have pos (s) : 0 ≤ mass s := by dsimp [mass]; positivity
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => mul_le_mul_of_nonneg_left (bound s) (pos s))
  simp_rw [mul_add, Finset.sum_add_distrib] at total
  have norm : (∑ s, mass s * (1/4 : ℝ)) = 1/4 := by
    simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [norm] at total
  by_cases h : 1/8 ≤ ∑ s, mass s * |estimate s|
  · exact le_max_of_le_left h
  · apply le_max_of_le_right
    linarith

/-- Extend an indistinguishable positive model pair by a finite observed
child with the same strictly positive kernel in both models. A noisy copy
of a separating event transfers nonidentification to the child itself. -/
theorem positiveWitnessChild {S : Type*} [Fintype S]
    (obs₀ obs₁ do₀ do₁ : S → ℝ) (event : S → Prop) [DecidablePred event]
    (same : obs₀ = obs₁) (positive : ∀ s, 0 < obs₀ s)
    (mass₀ : ∑ s, do₀ s = 1) (mass₁ : ∑ s, do₁ s = 1)
    (gap : (∑ s, if event s then do₀ s else 0) ≠ ∑ s, if event s then do₁ s else 0)
    (lo hi : ℝ) (low : 0 < lo ∧ lo < 1) (high : 0 < hi ∧ hi < 1) (signal : hi ≠ lo) :
    let k := fun s => if event s then hi else lo
    let extend := fun (p : S → ℝ) s (b : Bool) => p s * (if b then k s else 1-k s)
    extend obs₀ = extend obs₁ ∧ (∀ s b, 0 < extend obs₀ s b) ∧
      (∑ s, extend do₀ s true) ≠ ∑ s, extend do₁ s true := by
  intro k extend
  have marginal (p : S → ℝ) (total : ∑ s, p s = 1) :
      (∑ s, extend p s true) = lo + (hi-lo) * ∑ s, if event s then p s else 0 := by
    have base : (∑ s, p s * lo) = lo := by rw [← Finset.sum_mul, total, one_mul]
    calc
      _ = ∑ s, (p s * lo + (hi-lo) * (if event s then p s else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp [extend,k]
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, base, ← Finset.mul_sum]
  refine ⟨congrArg extend same, ?_, ?_⟩
  · intro s b
    apply mul_pos (positive s)
    cases b <;> by_cases h : event s <;> simp [k,h,low,high,sub_pos]
  · rw [marginal _ mass₀, marginal _ mass₁]
    exact fun h => gap (mul_left_cancel₀ (sub_ne_zero.mpr signal) (add_left_cancel h))

/-- The observational mass of a full district configuration with uniform
edge bits and independent uniform padding outside the district. -/
noncomputable def districtCellMass {vs forest : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest))
    (w : DistrictVertex vs → ZMod 2) : ℚ :=
  (Nat.card {z // fullDistrictObservation model z = w} : ℚ) /
    Nat.card ((DistrictEdge g forest → ZMod 2) × (DistrictVertex vs → ZMod 2))

theorem reportedPositiveRootContrast (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ vs.filter (fun v => !x.contains v)) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    ∃ (roots : List Nat) (r : DistrictVertex vs)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
      DistrictOnGraph outer ∧ DistrictOnGraph inner ∧ roots ⊆ small ∧
      r.val ∉ x ∧ (∃ v, v.val = r.val ∧ outer.next v = none) ∧
      (∃ v, v.val = r.val ∧ inner.next v = none) ∧
      r.val ∈ roots ∧
      (let D := DistrictVertex (ancestors g (minus vs x) y)
       ∃ next : D → Option D, ∃ order : ∀ u v, next u = some v → rank u.val < rank v.val,
        (∀ u v, next u = some v → (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x) ∧
        ∀ (domain : List Nat) (bits : DistrictVertex domain → ZMod 2) (noise : D → ZMod 2),
          (∑ v : D, if v.val ∈ y then GraphIdentification.forestResponse next
            (fun u => rank u.val) order (fun u => rootInput roots bits u + noise u) v else 0) =
          (∑ v, if v.val ∈ roots then bits v else 0) + ∑ u, noise u) ∧
      (∀ assigned : Nat → ZMod 2,
        let risk := fun {domain : List Nat}
          (m : GraphIdentification.BinaryDistrict (DistrictVertex domain) (DistrictEdge g domain)) =>
          (Nat.card {z // (∑ v, if v.val ∈ roots then districtDoResponse m x assigned z v else 0) = 1} : ℚ) /
            Nat.card (DistrictEdge g domain → ZMod 2)
        risk outer = 1/2 ∧ risk inner = 0) ∧
      ∀ (flip : ZMod 2 → ℚ), (∀ b, 0 < flip b) →
      let table := fun (mass : (DistrictVertex vs → ZMod 2) → ℚ) (w : DistrictVertex vs → ZMod 2) =>
        ∑ b, flip b * mass (fun i => w i - if i = r then b else 0)
      table (districtCellMass outer) = table (districtCellMass inner) ∧
        ∀ w, 0 < table (districtCellMass outer) w := by
  classical
  obtain ⟨roots,hn,sub,paths,outer,inner,co,ci,so,si,ho,hi,contrast⟩ :=
    reportedRootInterventionWithSinks g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil roots hn
  have nested := (reportedHedgeStage g fuel vs y x p inside enough big small reported).nested
  have whole := (reportedOuterTreated g fuel vs y x p big small inside enough outcome untreated reported).1
  let r : DistrictVertex vs := ⟨a,List.mem_toFinset.mpr (whole (nested (sub ha)))⟩
  refine ⟨roots,r,outer,inner,co,ci,sub,(reportedInnerUntreated g fuel vs y x p inside enough outcome untreated big small reported _ (sub ha)).2,
    ⟨⟨a,List.mem_toFinset.mpr (nested (sub ha))⟩,rfl,(so _).mpr ha⟩,
    ⟨⟨a,List.mem_toFinset.mpr (sub ha)⟩,rfl,(si _).mpr ha⟩,ha,?_,?_,?_⟩
  · intro D
    obtain ⟨subDomain,next,edges,channel⟩ := originalOutcomeChannel g vs x y roots untreated paths rank ordered
    let order := fun u v h => ordered _ _ (edges u v h).1
    refine ⟨next,order,edges,?_⟩
    intro domain bits noise
    obtain ⟨val,eqs,parity⟩ := channel (fun u => rootInput roots bits u + noise u)
    have sol := (GraphIdentification.forestSolution next _ order _ val).mp eqs
    simpa only [sol,Finset.sum_add_distrib,rootInputSum roots subDomain] using parity
  · intro assigned risk
    obtain ⟨v,fit,odd⟩ := (contrast 0).1
    obtain ⟨z,rfl⟩ := (districtDoRange outer x 0 v).mp fit
    let q : (DistrictVertex big → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk'
      (fun b => ∑ v, if v.val ∈ roots then b v else 0) (by
        intro b c
        simp [Pi.add_apply,ite_add_zero,Finset.sum_add_distrib])
    refine ⟨parityMassOfZeroWitness outer x q ⟨z,odd⟩ assigned,?_⟩
    haveI : IsEmpty {z // (∑ v, if v.val ∈ roots then districtDoResponse inner x assigned z v else 0) = 1} :=
      ⟨fun z => zero_ne_one (((contrast assigned).2 _ ((districtDoRange inner x assigned _).mpr
        ⟨z.val,rfl⟩)).symm.trans z.property)⟩
    dsimp only [risk]
    rw [Nat.card_of_isEmpty]
    simp
  intro flip pos table
  have same : districtCellMass (vs := vs) outer = districtCellMass inner := by
    funext w
    simpa [districtCellMass] using fullDistrictLaw outer inner whole nested sub ho hi (fun _ => ()) w ()
  refine ⟨congrArg table same,?_⟩
  intro w
  apply Finset.sum_pos'
  · intro b _
    apply mul_nonneg (pos b).le
    unfold districtCellMass
    positivity
  · let b := ∑ v, if v.val ∈ roots then w v else 0
    let even := fun i => w i - if i = r then b else 0
    have mem : even ∈ Set.range (fullDistrictObservation (vs := vs) outer) := by
      rw [fullDistrictSupport outer whole (sub.trans nested) ho]
      change (∑ v, if v.val ∈ roots then even v else 0) = 0
      have term (v : DistrictVertex vs) : (if v.val ∈ roots then even v else 0) =
          (if v.val ∈ roots then w v else 0) - (if v = r then b else 0) := by
        by_cases h : v = r
        · subst v; simp [even,r,ha]
        · simp [even,h]
      simp_rw [term]
      simp [Finset.sum_sub_distrib,b]
    obtain ⟨z,hz⟩ := mem
    haveI : Nonempty {z // fullDistrictObservation (vs := vs) outer z = even} := ⟨⟨z,hz⟩⟩
    refine ⟨b,Finset.mem_univ _,mul_pos (pos b) ?_⟩
    change 0 < districtCellMass outer even
    unfold districtCellMass
    apply div_pos <;> exact_mod_cast Nat.card_pos

theorem reportedPositiveRootTable (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ vs.filter (fun v => !x.contains v)) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    ∃ (r : DistrictVertex vs)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small)),
      r.val ∉ x ∧ (∃ v, v.val = r.val ∧ outer.next v = none) ∧
      (∃ v, v.val = r.val ∧ inner.next v = none) ∧
      ∀ (flip : ZMod 2 → ℚ), (∀ b, 0 < flip b) →
      let table := fun (mass : (DistrictVertex vs → ZMod 2) → ℚ) (w : DistrictVertex vs → ZMod 2) =>
        ∑ b, flip b * mass (fun i => w i - if i = r then b else 0)
      table (districtCellMass outer) = table (districtCellMass inner) ∧
        ∀ w, 0 < table (districtCellMass outer) w := by
  obtain ⟨_,r,outer,inner,_,_,_,free,so,si,_,_,_,tables⟩ :=
    reportedPositiveRootContrast g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  exact ⟨r,outer,inner,free,so,si,tables⟩

theorem districtCellMassTotal {vs forest : List Nat} {g : ADMG}
    (model : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest)) :
    ∑ w, districtCellMass (vs := vs) model w = 1 := by
  classical
  let f := fullDistrictObservation (vs := vs) model
  have fibers := Finset.card_eq_sum_card_fiberwise (f := ⇑f) (s := Finset.univ)
    (t := Finset.univ) (by simp)
  simp only [districtCellMass, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_div,
    ← Nat.cast_sum]
  rw [div_eq_one_iff_eq (by positivity)]
  exact_mod_cast fibers.symm

theorem rootFlipJointTotal {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (r : I) (P : (I → ZMod 2) → ℚ) (prob : ∑ w, P w = 1)
    (flip : ZMod 2 → ℚ) (norm : ∑ b, flip b = 1)
    (K : (I → ZMod 2) → T → ℚ) (rows : ∀ w, ∑ t, K w t = 1) :
    (∑ w : I → ZMod 2, ∑ t, (∑ b, flip b * P (fun i => w i - if i = r then b else 0)) *
      K w t) = 1 := by
  simp_rw [← Finset.mul_sum, rows, mul_one]
  rw [Finset.sum_comm]
  have perm (b : ZMod 2) : (∑ w : I → ZMod 2, P (fun i => w i - if i = r then b else 0)) = 1 := by
    let e : (I → ZMod 2) ≃ (I → ZMod 2) :=
      Equiv.subRight (fun i => if i = r then b else 0)
    exact (e.sum_comp P).trans prob
  simp_rw [← Finset.mul_sum,perm,mul_one]
  exact norm

/-- Positive probability for every combination of district and downstream
observations, using the same route that transmits the root parity. -/
theorem reportedPositiveJointTable (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ vs.filter (fun v => !x.contains v)) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let D := DistrictVertex (ancestors g (vs.filter (fun v => !x.contains v)) y)
    let W := DistrictVertex vs → ZMod 2
    ∃ (roots : List Nat) (r : DistrictVertex vs)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small))
      (next : D → Option D) (order : ∀ u v, next u = some v → rank u.val < rank v.val),
      DistrictOnGraph outer ∧ DistrictOnGraph inner ∧ roots ⊆ small ∧
      r.val ∈ roots ∧ r.val ∉ x ∧
      (∃ v, v.val = r.val ∧ outer.next v = none) ∧ (∃ v, v.val = r.val ∧ inner.next v = none) ∧
      (∀ u v, next u = some v → (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x) ∧
      (∀ (domain : List Nat) (bits : DistrictVertex domain → ZMod 2) (n : D → ZMod 2),
        (∑ v : D, if v.val ∈ y then GraphIdentification.forestResponse next
          (fun u => rank u.val) order (fun u => rootInput roots bits u + n u) v else 0) =
        (∑ v, if v.val ∈ roots then bits v else 0) + ∑ u, n u) ∧
      (∀ (domain : List Nat) (Z : Type) [Fintype Z] [Nonempty Z]
        (bits : Z → DistrictVertex domain → ZMod 2) (mass : (D → ZMod 2) → ℚ),
        (∑ n, mass n = 1) →
        let root := fun z => ∑ v, if v.val ∈ roots then bits z v else 0
        let odd := fun z (n : D → ZMod 2) => (∑ v : D, if v.val ∈ y then
          GraphIdentification.forestResponse next (fun u => rank u.val) order
            (fun u => rootInput roots (bits z) u + n u) v else 0) = 1
        let risk := (Nat.card {z // root z = 1} : ℚ) / Fintype.card Z
        let bias := ∑ n, mass n * (if (∑ u, n u) = 0 then 1 else -1)
        (∑ z, ∑ n, mass n * (if odd z n then 1 else 0)) / Fintype.card Z =
          (1-(1-2*risk)*bias)/2) ∧
      (∀ (domain : List Nat) (m : GraphIdentification.BinaryDistrict (DistrictVertex domain) (DistrictEdge g domain))
        (vroot : DistrictVertex domain), vroot.val = r.val → ∀ (assigned : Nat → ZMod 2)
        (mass : (D → ZMod 2) → ℚ), (∑ n, mass n = 1) →
        let bits := districtDoResponse m x assigned
        let risk := (Nat.card {z // (∑ v, if v.val ∈ roots then bits z v else 0) = 1} : ℚ) /
          Fintype.card (DistrictEdge g domain → ZMod 2)
        let bias := ∑ n, mass n * (if (∑ u, n u) = 0 then 1 else -1)
        let out := fun z (j : Fin 4 × (D → ZMod 2)) =>
          let changed := fun v => bits z v + if v = vroot then (if j.1 = 0 then 1 else 0) else 0
          ∑ v : D, if v.val ∈ y then GraphIdentification.forestResponse next
            (fun u => rank u.val) order (fun u => rootInput roots changed u + j.2 u) v else 0
        (∑ z, ∑ j : Fin 4 × (D → ZMod 2), mass j.2 / 4 * (if out z j = 1 then 1 else 0)) /
          Fintype.card (DistrictEdge g domain → ZMod 2) = (1-(1-2*risk)*bias/2)/2) ∧
      (∀ assigned : Nat → ZMod 2,
        let risk := fun {domain : List Nat}
          (m : GraphIdentification.BinaryDistrict (DistrictVertex domain) (DistrictEdge g domain)) =>
          (Nat.card {z // (∑ v, if v.val ∈ roots then districtDoResponse m x assigned z v else 0) = 1} : ℚ) /
            Nat.card (DistrictEdge g domain → ZMod 2)
        risk outer = 1/2 ∧ risk inner = 0) ∧
      ∀ (flip : ZMod 2 → ℚ), (∀ b, 0 < flip b) →
      ∀ (mass : (D → ZMod 2) → ℚ), (∀ n, 0 < mass n) → (∑ n, mass n = 1) →
      ∃ K : W → (D → ZMod 2) → ℚ,
        (∀ w, ∑ t, K w t = 1) ∧
        (∀ (w : W) n, K w (GraphIdentification.forestResponse next (fun u => rank u.val) order
          (fun u => rootInput roots w u + n u)) = mass n) ∧
        let joint := fun (P : W → ℚ) (w : W) t =>
          (∑ b, flip b * P (fun i => w i - if i = r then b else 0)) * K w t
        joint (districtCellMass outer) = joint (districtCellMass inner) ∧
          (∀ w t, 0 < joint (districtCellMass outer) w t) ∧
          ((∑ b, flip b = 1) → ∑ w, ∑ t, joint (districtCellMass outer) w t = 1) := by
  classical
  intro D W
  obtain ⟨roots,r,outer,inner,co,ci,sub,free,so,si,member,routing,risk,tables⟩ :=
    reportedPositiveRootContrast g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  obtain ⟨next,order,edges,parity⟩ := routing
  refine ⟨roots,r,outer,inner,next,order,co,ci,sub,member,free,so,si,edges,parity,?_,?_,risk,?_⟩
  · intro domain Z _ _ bits mass total
    apply GraphIdentification.routedOutcomeRisk _ _ _ _ mass total
    exact fun z n => parity domain (bits z) n
  · intro domain m vroot same assigned mass total bits risk₀ bias out
    apply GraphIdentification.quarterFlipRoutedRisk _ _ _ _ mass total
    intro z j
    dsimp only [out]
    refine (parity domain (fun v => bits z v + if v = vroot then (if j.1 = 0 then 1 else 0) else 0) j.2).trans ?_
    have hr : vroot.val ∈ roots := same ▸ member
    have split (v : DistrictVertex domain) :
        (if v.val ∈ roots then bits z v + (if v = vroot then (if j.1 = 0 then 1 else 0) else 0) else 0) =
        (if v.val ∈ roots then bits z v else 0) + (if v = vroot then (if j.1 = 0 then 1 else 0) else 0) := by
      by_cases h : v = vroot
      · subst v; simp [hr]
      · simp [h]
    simp_rw [split]
    simp [Finset.sum_add_distrib, add_assoc]
    rfl
  intro flip fp mass mp total
  have kernels (w : W) := GraphIdentification.noisyForestConditionalLaw next _ order
    (rootInput roots w) mass mp total
  choose K kp knorm ksolve using kernels
  refine ⟨K,knorm,ksolve,?_⟩
  intro joint
  obtain ⟨equal,positive⟩ := tables flip fp
  constructor
  · funext w t
    exact congrArg (fun a => a * K w t) (congrFun equal w)
  · refine ⟨fun w t => mul_pos (positive w) (kp w t), ?_⟩
    intro norm
    exact rootFlipJointTotal r _ (districtCellMassTotal outer) flip norm K knorm

/-- The queried odd-outcome probability with a quarter-probability root
flip and independent quarter-probability flips at all routing vertices. -/
noncomputable def noisyQueryRisk {g : ADMG} {domain routeDomain : List Nat}
    (roots y x : List Nat) (m : GraphIdentification.BinaryDistrict (DistrictVertex domain) (DistrictEdge g domain))
    (r : DistrictVertex domain) (next : DistrictVertex routeDomain → Option (DistrictVertex routeDomain))
    (rank : DistrictVertex routeDomain → Nat) (order : ∀ u v, next u = some v → rank u < rank v)
    (assigned : Nat → ZMod 2) : ℚ :=
  let D := DistrictVertex routeDomain
  let bits := districtDoResponse m x assigned
  let mass := fun (n : D → ZMod 2) => ∏ v, if n v = 0 then (1-1/4 : ℚ) else 1/4
  let out := fun z (j : Fin 4 × (D → ZMod 2)) =>
    let changed := fun v => bits z v + if v = r then (if j.1 = 0 then 1 else 0) else 0
    ∑ v : D, if v.val ∈ y then GraphIdentification.forestResponse next rank order
      (fun u => rootInput roots changed u + j.2 u) v else 0
  (∑ z, ∑ j : Fin 4 × (D → ZMod 2), mass j.2 / 4 * (if out z j = 1 then 1 else 0)) /
    Fintype.card (DistrictEdge g domain → ZMod 2)

theorem reportedPositiveNonrecovery (g : ADMG) (fuel : Nat) (vs y x : List Nat) (p : Expr)
    (inside : x ⊆ vs) (enough : recursionRank vs x < fuel)
    (outcome : y ≠ []) (untreated : y ⊆ vs.filter (fun v => !x.contains v)) (big small : List Nat)
    (reported : identify g fuel vs y x p = .error (.hedge big small))
    (rank : Nat → Nat) (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v) :
    let D := DistrictVertex (ancestors g (vs.filter (fun v => !x.contains v)) y)
    let W := DistrictVertex vs → ZMod 2
    ∃ (roots : List Nat) (r : DistrictVertex vs) (a : DistrictVertex big) (b : DistrictVertex small)
      (outer : GraphIdentification.BinaryDistrict (DistrictVertex big) (DistrictEdge g big))
      (inner : GraphIdentification.BinaryDistrict (DistrictVertex small) (DistrictEdge g small))
      (next : D → Option D) (order : ∀ u v, next u = some v → rank u.val < rank v.val)
      (K : W → (D → ZMod 2) → ℚ),
      let joint := fun (P : W → ℚ) (w : W) t =>
        (∑ j : ZMod 2, (if j = 0 then (3/4 : ℚ) else 1/4) *
          P (fun i => w i - if i = r then j else 0)) * K w t
      DistrictOnGraph outer ∧ DistrictOnGraph inner ∧ roots ⊆ small ∧
      a.val = r.val ∧ b.val = r.val ∧ r.val ∈ roots ∧ r.val ∉ x ∧
      outer.next a = none ∧ inner.next b = none ∧
      (∀ u v, next u = some v → (u.val,v.val) ∈ g.directed ∧ u.val ∉ x ∧ v.val ∉ x) ∧
      (∀ (w : W) (n : D → ZMod 2), K w (GraphIdentification.forestResponse next (fun u => rank u.val) order
        (fun u => rootInput roots w u + n u)) =
          ∏ v, if n v = 0 then (1-1/4 : ℚ) else 1/4) ∧
      joint (districtCellMass outer) = joint (districtCellMass inner) ∧
      (∀ w t, 0 < joint (districtCellMass outer) w t) ∧
      (∑ w, ∑ t, joint (districtCellMass outer) w t = 1) ∧
      ∀ assigned, ¬ ∃ F : (W → (D → ZMod 2) → ℚ) → ℚ,
        F (joint (districtCellMass outer)) = noisyQueryRisk roots y x outer a next _ order assigned ∧
        F (joint (districtCellMass inner)) = noisyQueryRisk roots y x inner b next _ order assigned := by
  classical
  intro D W
  obtain ⟨roots,r,outer,inner,next,order,co,ci,sub,member,free,⟨a,ha,sa⟩,⟨b,hb,sb⟩,edges,_,_,calcRisk,risks,tables⟩ :=
    reportedPositiveJointTable g fuel vs y x p inside enough outcome untreated big small reported rank ordered
  let mass := fun (n : D → ZMod 2) => ∏ v, if n v = 0 then (1-1/4 : ℚ) else 1/4
  obtain ⟨mp,mt,bias⟩ := GraphIdentification.independentNoiseParity (fun _ : D => (1/4 : ℚ)) (by intro; norm_num)
  let flip := fun j : ZMod 2 => if j = 0 then (3/4 : ℚ) else 1/4
  have fp (j) : 0 < flip j := by dsimp [flip]; split <;> norm_num
  have ft : ∑ j, flip j = 1 := by change ∑ j : Fin 2, flip j = 1; rw [Fin.sum_univ_two]; norm_num [flip]
  obtain ⟨K,_,channel,eq,pos,total⟩ := tables flip fp mass mp mt
  refine ⟨roots,r,a,b,outer,inner,next,order,K,co,ci,sub,ha,hb,member,free,sa,sb,edges,channel,eq,pos,total ft,?_⟩
  intro assigned
  rintro ⟨F,h₀,h₁⟩
  have h := (h₀.symm.trans (congrArg F eq)).trans h₁
  unfold noisyQueryRisk at h
  rw [calcRisk big outer a ha assigned mass mt, calcRisk small inner b hb assigned mass mt] at h
  obtain ⟨ro,ri⟩ := risks assigned
  simp only [Nat.card_eq_fintype_card] at ro ri h
  rw [ro,ri] at h
  change (∑ n, mass n * (if (∑ u, n u) = 0 then 1 else -1)) = _ at bias
  rw [bias] at h
  have positive : 0 < ∏ _v : D, (1-2*(1/4 : ℚ)) := Finset.prod_pos (fun _ _ => by norm_num)
  linarith

/-- The hidden input of a district equation reads only incident bidirected
edges. Two distinct vertices sharing an input are adjacent in the ADMG. -/
theorem districtPrimitiveLocality (g : ADMG) (vs : List Nat) :
    let child := fun (e : DistrictEdge g vs) (i : Nat) => e.val.1.val = i ∨ e.val.2.val = i
    (∀ e i j, child e i → child e j → i ≠ j →
      (i,j) ∈ g.bidirected ∨ (j,i) ∈ g.bidirected) ∧
    ∀ (v : DistrictVertex vs) (z z' : DistrictEdge g vs → ZMod 2),
      (∀ e, child e v.val → z e = z' e) →
      (∑ e, z e * ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0))) =
        ∑ e, z' e * ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)) := by
  intro child
  constructor
  · intro e i j hi hj ne
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (ne rfl).elim
    · exact Or.inl e.property
    · exact Or.inr e.property
    · exact (ne rfl).elim
  · intro v z z' agree
    apply Finset.sum_congr rfl
    intro e _
    by_cases l : e.val.1 = v
    · rw [agree e (Or.inl (congrArg Subtype.val l))]
    by_cases r : e.val.2 = v
    · rw [agree e (Or.inr (congrArg Subtype.val r))]
    simp [l,r]

/-- The selected district forest reads only parents in the original graph,
including when a label is converted back into a typed district vertex. -/
theorem districtParentLocality (g : ADMG) (vs : List Nat) (single : districts g vs = [vs])
    (base : DistrictVertex vs) (next : Nat → Option Nat) (rank : Nat → Nat)
    (ordered : ∀ u v, (u,v) ∈ g.directed → rank u < rank v)
    (closed : ∀ u ∈ vs, ∀ v, next u = some v → v ∈ vs ∧ (u,v) ∈ g.directed) :
    let m := graphBinaryDistrict g vs single base next rank ordered closed
    ∀ (v : DistrictVertex vs) (w w' : DistrictVertex vs → ZMod 2),
      (∀ u : DistrictVertex vs, (u.val,v.val) ∈ g.directed → w u = w' u) →
      (∑ u, if m.next u = some v then w u else 0) =
        ∑ u, if m.next u = some v then w' u else 0 := by
  intro m v w w' agree
  apply Finset.sum_congr rfl
  intro u _
  by_cases edge : m.next u = some v
  · simp only [edge,if_true]
    apply agree
    obtain ⟨j,hj,hv⟩ := Option.map_eq_some_iff.mp edge
    obtain ⟨member,parent⟩ := closed u (List.mem_toFinset.mp u.property) j hj
    have label := congrArg Subtype.val hv
    simp [member] at label
    simpa [← label] using parent
  · simp [edge]

/-- A triangular two-bit update induces a point-mass kernel. The second
equation can read the first bit of its own vertex. -/
noncomputable def pairedNodeKernel {H : Type*}
    (first : H → (Nat → ZMod 2 × ZMod 2) → ZMod 2)
    (second : H → (Nat → ZMod 2 × ZMod 2) → ZMod 2 → ZMod 2)
    (i : Nat) (h : H) (a : Nat → ZMod 2 × ZMod 2) : ℝ :=
  if (a i).1 = first h a ∧ (a i).2 = second h a (a i).1 then 1 else 0

theorem pairedNodeKernelProperties {H U : Type*} (g : ADMG) (i : Nat) (child : H → Prop)
    (first : (H → U) → (Nat → ZMod 2 × ZMod 2) → ZMod 2)
    (second : (H → U) → (Nat → ZMod 2 × ZMod 2) → ZMod 2 → ZMod 2)
    (acyclic : (i,i) ∉ g.directed)
    (reads : ∀ h k a b, (∀ j, child j → h j = k j) →
      (∀ j, (j,i) ∈ g.directed → a j = b j) → first h a = first k b ∧ second h a = second k b) :
    let f := pairedNodeKernel first second i
    (∀ h a, 0 ≤ f h a) ∧ (∀ h a, ∑ x, f h (Function.update a i x) = 1) ∧
    (∀ h k a, (∀ j, child j → h j = k j) → f h a = f k a) ∧
    (∀ h j, i ≠ j → (j,i) ∉ g.directed → ∀ a x, f h (Function.update a j x) = f h a) := by
  intro f
  have fixed h a j x (absent : (j,i) ∉ g.directed) :=
    reads h h (Function.update a j x) a (fun _ _ => rfl) (fun k hk =>
      Function.update_of_ne (show k ≠ j from fun eq => absent (eq ▸ hk)) _ _)
  refine ⟨?_,?_,?_,?_⟩
  · intro h a
    dsimp [f,pairedNodeKernel]
    split <;> norm_num
  · intro h a
    let answer := (first h a, second h a (first h a))
    have entry (x : ZMod 2 × ZMod 2) : f h (Function.update a i x) =
        if x = answer then 1 else 0 := by
      obtain ⟨one,two⟩ := fixed h a i x acyclic
      simp only [f,pairedNodeKernel,Function.update_self,one,two]
      congr 1
      apply propext
      constructor
      · rintro ⟨hx,hy⟩
        exact Prod.ext hx (hy.trans (congrArg (second h a) hx))
      · rintro rfl
        exact ⟨rfl,rfl⟩
    simp_rw [entry]
    simp
  · intro h k a same
    obtain ⟨one,two⟩ := reads h k a a same (fun _ _ => rfl)
    simp [f,pairedNodeKernel,one,two]
  · intro h j ne absent a x
    obtain ⟨one,two⟩ := fixed h a j x absent
    simp [f,pairedNodeKernel,one,two,Function.update_of_ne ne]

/-- The product over the free vertices in the ID functional selects
exactly the assignments solving every uncut structural equation. -/
theorem pairedKernelProduct {H : Type*} (free : List Nat)
    (first : Nat → H → (Nat → ZMod 2 × ZMod 2) → ZMod 2)
    (second : Nat → H → (Nat → ZMod 2 × ZMod 2) → ZMod 2 → ZMod 2)
    (h : H) (a : Nat → ZMod 2 × ZMod 2) :
    (free.map (fun i => pairedNodeKernel (first i) (second i) i h a)).prod =
      if ∀ i ∈ free, (a i).1 = first i h a ∧ (a i).2 = second i h a (a i).1 then 1 else 0 := by
  induction free with
  | nil => simp
  | cons i rest ih =>
    by_cases head : (a i).1 = first i h a ∧ (a i).2 = second i h a (a i).1
    · simp [pairedNodeKernel, List.map_cons,List.prod_cons,head, ← ih]
    · simp [pairedNodeKernel,head]

/-- Indices for independent edge bits, padding bits, a root flip and
routing flips. Private bits have one child even if their indices coincide
as vertex labels. -/
abbrev WitnessPrimitive (g : ADMG) (forest vs route : List Nat) :=
  DistrictEdge g forest ⊕ (DistrictVertex vs ⊕ (Unit ⊕ DistrictVertex route))

def witnessPrimitiveChild {g : ADMG} {forest vs route : List Nat} (r : Nat) :
    WitnessPrimitive g forest vs route → Nat → Prop
  | .inl e, i => e.val.1.val = i ∨ e.val.2.val = i
  | .inr (.inl v), i => v.val = i
  | .inr (.inr (.inl _)), i => r = i
  | .inr (.inr (.inr v)), i => v.val = i

noncomputable def witnessPrimitiveWeight {g : ADMG} {forest vs route : List Nat} :
    WitnessPrimitive g forest vs route → ZMod 2 → ℝ
  | .inl _, _ => 1/2
  | .inr (.inl _), _ => 1/2
  | .inr (.inr _), b => if b = 0 then 3/4 else 1/4

theorem witnessPrimitiveLaw (g : ADMG) (forest vs route : List Nat) (r : Nat) :
    let H := WitnessPrimitive g forest vs route
    let w : H → ZMod 2 → ℝ := witnessPrimitiveWeight
    (∀ j, ∑ b, w j b = 1) ∧ (∀ j b, 0 < w j b) ∧
    (∑ h : H → ZMod 2, ∏ j, w j (h j)) = 1 ∧
    ∀ (j : H) i k, witnessPrimitiveChild r j i → witnessPrimitiveChild r j k →
      i ≠ k → (i,k) ∈ g.bidirected ∨ (k,i) ∈ g.bidirected := by
  intro H w
  have norm (j : H) : ∑ b, w j b = 1 := by
    change ∑ b : Fin 2, w j b = 1
    rw [Fin.sum_univ_two]
    rcases j with e|v|v <;> norm_num [w,witnessPrimitiveWeight]
  refine ⟨norm,?_,?_,?_⟩
  · intro j b
    rcases j with e|v|v <;> dsimp [w,witnessPrimitiveWeight] <;> by_cases h : b = 0 <;> simp [h]
  · rw [← Fintype.prod_sum w]
    simp [norm]
  · intro j i k hi hk ne
    rcases j with e|v|u|v
    · exact (districtPrimitiveLocality g forest).1 e i k hi hk ne
    all_goals exact (ne (hi.symm.trans hk)).elim

/-- The primitive product gives the weight used in the two-layer witness
calculation for every individual hidden assignment. -/
theorem witnessPrimitiveProduct {g : ADMG} {forest vs route : List Nat}
    (h : WitnessPrimitive g forest vs route → ZMod 2) :
    (∏ j, witnessPrimitiveWeight j (h j)) =
      ((1/2 : ℝ) ^ Fintype.card (DistrictEdge g forest)) *
      ((1/2 : ℝ) ^ Fintype.card (DistrictVertex vs)) *
      (if h (.inr (.inr (.inl ()))) = 0 then 3/4 else 1/4) *
      ∏ v : DistrictVertex route, (if h (.inr (.inr (.inr v))) = 0 then 3/4 else 1/4) := by
  simp [WitnessPrimitive,Fintype.prod_sum_type,witnessPrimitiveWeight,mul_assoc]

/-- Marginalize any response, including a structural-equation indicator,
under the primitive ID weights. Each tuple of the four input types occurs
exactly once in the nested sum. -/
theorem witnessPrimitiveAverage {g : ADMG} {forest vs route : List Nat}
    (response : (DistrictEdge g forest → ZMod 2) → (DistrictVertex vs → ZMod 2) →
      ZMod 2 → (DistrictVertex route → ZMod 2) → ℝ) :
    (∑ h : WitnessPrimitive g forest vs route → ZMod 2, (∏ j, witnessPrimitiveWeight j (h j)) *
      response (fun e => h (.inl e)) (fun v => h (.inr (.inl v))) (h (.inr (.inr (.inl ()))))
        (fun v => h (.inr (.inr (.inr v))))) =
    ∑ e, ∑ p, ∑ b, ∑ n,
      ((1/2 : ℝ)^Fintype.card (DistrictEdge g forest) * (1/2 : ℝ)^Fintype.card (DistrictVertex vs) *
        (if b = 0 then 3/4 else 1/4) *
        (∏ v, if n v = 0 then 3/4 else 1/4)) * response e p b n := by
  classical
  let E := DistrictEdge g forest → ZMod 2
  let P := DistrictVertex vs → ZMod 2
  let N := DistrictVertex route → ZMod 2
  let equiv : (WitnessPrimitive g forest vs route → ZMod 2) ≃ E × P × ZMod 2 × N :=
    { toFun := fun h => (fun e => h (.inl e), fun v => h (.inr (.inl v)),
          h (.inr (.inr (.inl ()))), fun v => h (.inr (.inr (.inr v))))
      invFun := fun t => Sum.elim t.1 (Sum.elim t.2.1 (Sum.elim (fun _ => t.2.2.1) t.2.2.2))
      left_inv := by intro h; funext j; rcases j with e|v|u|v <;> rfl
      right_inv := by intro t; rfl }
  let term := fun t : E × P × ZMod 2 × N =>
    ((1/2 : ℝ)^Fintype.card (DistrictEdge g forest) * (1/2 : ℝ)^Fintype.card (DistrictVertex vs) *
      (if t.2.2.1 = 0 then 3/4 else 1/4) *
      (∏ v, if t.2.2.2 v = 0 then 3/4 else 1/4)) * response t.1 t.2.1 t.2.2.1 t.2.2.2
  simp_rw [witnessPrimitiveProduct]
  change (∑ h, term (equiv h)) = _
  rw [equiv.sum_comp]
  simp only [term,Fintype.sum_prod_type]
  rfl

/-- Average an arbitrary downstream response over the actual district
observations or directly over all uniform edge and padding assignments. -/
theorem districtObservationAverage {g : ADMG} {vs forest : List Nat}
    (m : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest))
    (response : (DistrictVertex vs → ZMod 2) → ℚ) :
    (∑ z, response (fullDistrictObservation m z)) /
      Nat.card ((DistrictEdge g forest → ZMod 2) × (DistrictVertex vs → ZMod 2)) =
      ∑ w, districtCellMass m w * response w := by
  classical
  let f := fullDistrictObservation (vs := vs) m
  have group (w) : (∑ z, if f z = w then response w else 0) =
      (Nat.card {z // f z = w} : ℚ) * response w := by
    rw [← Finset.sum_filter]
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have regroup : (∑ z, response (f z)) = ∑ w, ∑ z, if f z = w then response w else 0 := by
    rw [Finset.sum_comm]
    simp
  change (∑ z, response (f z)) / _ = _
  rw [regroup,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [group]
  unfold districtCellMass
  dsimp [f]
  ring

/-- For fixed primitive inputs, the district and routing equations select
exactly the observation used in the positive table. Values outside the
district copy their padding bits. -/
theorem witnessObservationEquations {g : ADMG} {forest vs domain : List Nat}
    (m : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest))
    (sub : forest ⊆ vs) (r : DistrictVertex forest) (sink : m.next r = none)
    (roots : List Nat) (next : DistrictVertex domain → Option (DistrictVertex domain))
    (rank : DistrictVertex domain → Nat) (order : ∀ u v, next u = some v → rank u < rank v)
    (z : DistrictEdge g forest → ZMod 2) (pad : DistrictVertex vs → ZMod 2)
    (flip : ZMod 2) (noise : DistrictVertex domain → ZMod 2)
    (w : DistrictVertex vs → ZMod 2) (t : DistrictVertex domain → ZMod 2) :
    let incl := fun v : DistrictVertex forest => (⟨v.val,List.mem_toFinset.mpr (sub (List.mem_toFinset.mp v.property))⟩ : DistrictVertex vs)
    let obs := fun v => fullDistrictObservation m (z,pad) v + if v = incl r then flip else 0
    let src := fun v : DistrictVertex forest => ∑ e, z e * ((if m.left e = v then 1 else 0) - (if m.right e = v then 1 else 0))
    ((∀ v, w (incl v) = (∑ u, if m.next u = some v then w (incl u) else 0) +
        (src v + if v = r then flip else 0)) ∧
      (∀ v : DistrictVertex vs, v.val ∉ forest.toFinset → w v = pad v) ∧
      (∀ v, t v = (∑ u, if next u = some v then t u else 0) + (rootInput roots w v + noise v))) ↔
      w = obs ∧ t = GraphIdentification.forestResponse next rank order
        (fun v => rootInput roots obs v + noise v) := by
  intro incl obs src
  have within (v : DistrictVertex forest) : obs (incl v) = m.observe z v + if v = r then flip else 0 := by
    simp [obs,incl,fullDistrictObservation,List.mem_toFinset.mp v.property,Subtype.ext_iff]
  have outside (v : DistrictVertex vs) (hv : v.val ∉ forest.toFinset) : obs v = pad v := by
    have ne : v ≠ incl r := fun eq => hv (eq ▸ r.property)
    have no : v.val ∉ forest := fun h => hv (List.mem_toFinset.mpr h)
    simp [obs,fullDistrictObservation,no,ne]
  have first := GraphIdentification.forestSinkLocalFlip m.next m.rank m.ordered r sink src flip
  have solved : GraphIdentification.forestResponse m.next m.rank m.ordered
      (fun v => src v + if v = r then flip else 0) = fun v => obs (incl v) := by
    rw [first]
    funext v
    exact (within v).symm
  rw [GraphIdentification.forestSolution, solved]
  constructor
  · rintro ⟨h,padding,route⟩
    have hw : w = obs := by
      funext v
      by_cases hv : v.val ∈ forest.toFinset
      · exact congrFun h (⟨v.val,hv⟩ : DistrictVertex forest)
      · exact (padding v hv).trans (outside v hv).symm
    change w = obs at hw
    exact ⟨hw,hw ▸ (GraphIdentification.forestSolution ..).mp route⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,outside,(GraphIdentification.forestSolution ..).mpr rfl⟩

/-- With treatment fixed and the routing forest confined to untreated
vertices, the cut equations select the exact responses used in noisyQueryRisk. -/
theorem witnessInterventionEquations {g : ADMG} {forest domain : List Nat}
    (m : GraphIdentification.BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest))
    (r : DistrictVertex forest) (sink : m.next r = none) (roots x : List Nat) (free : r.val ∉ x)
    (next : DistrictVertex domain → Option (DistrictVertex domain))
    (rank : DistrictVertex domain → Nat) (order : ∀ u v, next u = some v → rank u < rank v)
    (assigned : Nat → ZMod 2) (z : DistrictEdge g forest → ZMod 2)
    (flip : ZMod 2) (noise : DistrictVertex domain → ZMod 2)
    (w : DistrictVertex forest → ZMod 2) (t : DistrictVertex domain → ZMod 2) :
    let obs := fun v => districtDoResponse m x assigned z v + if v = r then flip else 0
    let cut := fun u => (m.next u).filter (fun v => !x.contains v.val)
    let bits := fun v : DistrictVertex forest => if v.val ∈ x then assigned v.val else
      (∑ e, z e * ((if m.left e = v then 1 else 0) - (if m.right e = v then 1 else 0))) +
        (if v = r then flip else 0)
    ((∀ v, w v = (∑ u, if cut u = some v then w u else 0) + bits v) ∧
      (∀ v, t v = (∑ u, if next u = some v then t u else 0) + (rootInput roots w v + noise v))) ↔
      w = obs ∧ t = GraphIdentification.forestResponse next rank order
        (fun v => rootInput roots obs v + noise v) := by
  intro obs cut bits
  let ord := fun u v (h : cut u = some v) => m.ordered u v (Option.filter_eq_some.mp h).1
  rw [GraphIdentification.forestSolution cut m.rank ord, districtDoRootFlip m x assigned z r sink free flip]
  constructor
  · rintro ⟨hw,route⟩
    change w = obs at hw
    exact ⟨hw,hw ▸ (GraphIdentification.forestSolution ..).mp route⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,(GraphIdentification.forestSolution ..).mpr rfl⟩

end CausalEconometrics.GraphID
