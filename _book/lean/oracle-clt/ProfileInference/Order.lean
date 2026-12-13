import OracleCLT

namespace CausalEconometrics.Bootstrap
noncomputable section

variable {B : ℕ}

/-- Zero-based order statistic, with multiplicity. -/
def order (k : Fin B) (x : Fin B → ℝ) := x (Tuple.sort x k)

theorem continuousOrder (k : Fin B) : Continuous (order k) := by
  classical
  rw [continuous_iff_isClosed]
  intro s hs
  have eq : order k ⁻¹' s = ⋃ σ : Equiv.Perm (Fin B),
      {x : Fin B → ℝ | Monotone (x ∘ σ)} ∩ {x | x (σ k) ∈ s} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨Tuple.sort x,Tuple.monotone_sort _,h⟩
    · rintro ⟨σ,h,m⟩
      have eq : x (σ k) = order k x := congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) k
      rwa [← eq]
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro σ
  apply IsClosed.inter _ (hs.preimage (continuous_apply _))
  have mono : {x : Fin B → ℝ | Monotone (x ∘ σ)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x (σ i) ≤ x (σ j)} := by
    ext x
    simp [Monotone]
  rw [mono]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply _) (continuous_apply _)

theorem orderMono (x : Fin B → ℝ) : Monotone (fun k => order k x) :=
  Tuple.monotone_sort x

theorem orderCount (k : Fin B) (x : Fin B → ℝ) (a : ℝ) :
    a < order k x ↔ (∑ j, if x j ≤ a then 1 else 0 : ℕ) ≤ k.val := by
  rw [← Equiv.sum_comp (Tuple.sort x) (fun j => if x j ≤ a then (1:ℕ) else 0),Finset.sum_boole,
    Nat.cast_id,← not_lt,← not_le (a := order k x)]
  exact not_congr (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).symm

theorem orderAffine (k : Fin B) (x : Fin B → ℝ) (s c : ℝ) (pos : 0 < s) :
    order k (fun i => s * (x i - c)) = s * (order k x - c) := by
  have h : Monotone ((fun i => s * (x i - c)) ∘ Tuple.sort x) :=
    fun _ _ ij => mul_le_mul_of_nonneg_left (sub_le_sub_right (Tuple.monotone_sort x ij) c) pos.le
  exact (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) k).symm

theorem orderNeg (k : Fin B) (x : Fin B → ℝ) :
    order k (-x) = -order k.rev x := by
  have h : Monotone ((-x) ∘ (Fin.revPerm.trans (Tuple.sort x))) :=
    fun _ _ ij => neg_le_neg (Tuple.monotone_sort x (Fin.rev_le_rev.mpr ij))
  exact (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) k).symm

/-- Interpolate between two order statistics, as in the R type 7 rule. -/
def blend (i j : Fin B) (r : ℝ) (x : Fin B → ℝ) :=
  (1-r) * order i x + r * order j x

theorem continuousBlend (i j : Fin B) (r : ℝ) : Continuous (blend i j r) :=
  (continuous_const.mul (continuousOrder _)).add (continuous_const.mul (continuousOrder _))

theorem blendBounds {i j : Fin B} {r : ℝ} (ij : i ≤ j) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (x : Fin B → ℝ) : order i x ≤ blend i j r x ∧ blend i j r x ≤ order j x := by
  unfold blend
  have h := orderMono x ij
  constructor <;> nlinarith [hr.1,hr.2]

theorem blendNeg (i j : Fin B) (r : ℝ) (x : Fin B → ℝ) :
    blend i j r (-x) = -blend j.rev i.rev (1-r) x := by
  unfold blend
  rw [orderNeg,orderNeg]
  ring

theorem blendAffine (i j : Fin B) (r : ℝ) (x : Fin B → ℝ) (s c : ℝ) (pos : 0 < s) :
    blend i j r (fun k => s * (x k - c)) = s * (blend i j r x - c) := by
  unfold blend
  rw [orderAffine _ _ _ _ pos,orderAffine _ _ _ _ pos]
  ring

/-- Leave out coordinate i. A strict miss means at most k of the other
B entries are at or below it. The omitted entry itself contributes one. -/
theorem leaveCount (x : Fin (B+1) → ℝ) (k : Fin B) (i : Fin (B+1)) :
    x i < order k (x ∘ i.succAbove) ↔
      (∑ j, if x j ≤ x i then 1 else 0 : ℕ) ≤ k.val+1 := by
  rw [orderCount,Fin.sum_univ_succAbove (fun j => if x j ≤ x i then (1:ℕ) else 0) i]
  simp only [le_refl,ite_true,Function.comp_apply]
  omega

theorem countAtOrder (x : Fin B → ℝ) (inj : Function.Injective x) (i : Fin B) :
    (∑ j, if x j ≤ order i x then 1 else 0 : ℕ) = i.val+1 := by
  have strict : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (inj.comp (Tuple.sort x).injective)
  rw [← Equiv.sum_comp (Tuple.sort x) (fun j => if x j ≤ order i x then (1:ℕ) else 0),
    Finset.sum_boole,Nat.cast_id,← Fin.card_Iic i]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iic]
  exact strict.le_iff_le

/-- Exactly k+1 choices of the omitted observation fall strictly below
the (k+1)st order statistic of the rest when all entries are distinct. -/
theorem leaveSum (x : Fin (B+1) → ℝ) (inj : Function.Injective x) (k : Fin B) :
    (∑ i, if x i < order k (x ∘ i.succAbove) then (1:ℝ) else 0) = k.val + 1 := by
  simp_rw [leaveCount]
  rw [← Equiv.sum_comp (Tuple.sort x),Finset.sum_boole]
  have eq : Finset.univ.filter (fun i => (∑ j, if x j ≤ order i x then 1 else 0 : ℕ) ≤ k.val+1)
      = Finset.Iic k.castSucc := by
    ext i
    simp [countAtOrder x inj,Fin.le_def]
  change (↑(Finset.univ.filter (fun i => (∑ j, if x j ≤ order i x then 1 else 0 : ℕ) ≤ k.val+1)).card : ℝ) = _
  rw [eq,Fin.card_Iic]
  simp

end
end CausalEconometrics.Bootstrap
