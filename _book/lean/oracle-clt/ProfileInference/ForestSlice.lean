import ProfileInference.ForestGrid

/-! Reduce the four-feature regression learner to the ordered grid.
The real threshold goes left on equality. -/

namespace CausalEconometrics.Forest
noncomputable section

abbrev Profile := ℝ × ℝ × ℝ × ℝ

inductive Feature | w1 | w2 | w3 | w4

def Feature.read : Feature → Profile → ℝ
  | .w1 => fun w => w.1
  | .w2 => fun w => w.2.1
  | .w3 => fun w => w.2.2.1
  | .w4 => fun w => w.2.2.2

def point (i j : ℕ) : Profile := ⟨0,1,coord i,coord j⟩

inductive RegressionTree
  | leaf (v : ℝ)
  | split (f : Feature) (r : ℝ) (l h : RegressionTree)

def RegressionTree.depth : RegressionTree → ℕ
  | .leaf _ => 0
  | .split _ _ l h => max l.depth h.depth + 1

def RegressionTree.eval : RegressionTree → Profile → ℝ
  | .leaf v => fun _ => v
  | .split f r l h => fun x => if f.read x ≤ r then l.eval x else h.eval x

private theorem threshold (r : ℝ) : ∃ k : ℕ, ∀ i, coord i ≤ r ↔ i < k := by
  have ex : ∃ k, r < coord k := by
    obtain ⟨k,h⟩ := exists_nat_gt (100*r)
    exact ⟨k,by unfold coord; linarith⟩
  refine ⟨Nat.find ex,fun i => ⟨fun h => ?_, fun h => le_of_not_gt (Nat.find_min ex h)⟩⟩
  by_contra! hi
  have hk := Nat.find_spec ex
  exact hk.not_ge (le_trans (add_le_add_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hi) (by norm_num : (0:ℝ) ≤ 100)) 1) h)

theorem RegressionTree.slice (t : RegressionTree) :
    ∃ u : Tree, u.depth ≤ t.depth ∧ ∀ i j, t.eval (point i j) = u.eval i j := by
  induction t with
  | leaf v => exact ⟨.leaf v, le_rfl, fun _ _ => rfl⟩
  | split f r l h il ih =>
    obtain ⟨a,da,ea⟩ := il
    obtain ⟨b,db,eb⟩ := ih
    obtain ⟨k,hk⟩ := threshold r
    simp only [depth]
    cases f with
    | w1 =>
      by_cases c : 0 ≤ r
      · exact ⟨a,by omega,fun i j => by simpa only [eval,point,Feature.read,c,↓reduceIte] using ea i j⟩
      · exact ⟨b,by omega,fun i j => by simpa only [eval,point,Feature.read,c,↓reduceIte] using eb i j⟩
    | w2 =>
      by_cases c : 1 ≤ r
      · exact ⟨a,by omega,fun i j => by simpa only [eval,point,Feature.read,c,↓reduceIte] using ea i j⟩
      · exact ⟨b,by omega,fun i j => by simpa only [eval,point,Feature.read,c,↓reduceIte] using eb i j⟩
    | w3 =>
      refine ⟨.row k a b,Nat.succ_le_succ (max_le_max da db),?_⟩
      intro i j
      simp only [eval,Tree.eval,ea,eb]
      simp only [Feature.read,point,hk]
    | w4 =>
      refine ⟨.col k a b,Nat.succ_le_succ (max_le_max da db),?_⟩
      intro i j
      simp only [eval,Tree.eval,ea,eb]
      simp only [Feature.read,point,hk]

structure Ranger where
  tree : Fin 500 → RegressionTree
  shallow : ∀ t, (tree t).depth ≤ 5

def Ranger.predict (R : Ranger) (x : Profile) := (∑ t, (R.tree t).eval x) / 500

theorem Ranger.slice (R : Ranger) :
    ∃ F : Ensemble, ∀ i j, R.predict (point i j) = F.predict i j := by
  choose u d e using fun t => (R.tree t).slice
  refine ⟨⟨u, fun t => (d t).trans (R.shallow t)⟩,?_⟩
  intro i j
  simp only [Ranger.predict,Ensemble.predict,e]

end
end CausalEconometrics.Forest
