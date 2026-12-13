import ProfileInference.LalondeCertificate

namespace CausalEconometrics.Entropy.Lalonde
open Regression
open ProfileInference (predictor)
noncomputable section

variable {l : List Record} {s : Col → ℕ} {base den : ℕ}

def features (l : List Record) (s : Col → ℕ) (i : Fin l.length) (j : Col) : ℝ :=
  (l.get i).feature j / (s j : ℝ)

def assignment (l : List Record) (i : Fin l.length) : ℝ := flag (l.get i)
def empirical (l : List Record) (_ : Fin l.length) : ℝ := 1 / (l.length : ℝ)
def weights (l : List Record) (base den : ℕ) (i : Fin l.length) : ℝ :=
  units base (l.get i) / (den : ℝ)

theorem totalReal (l : List Record) (f : Record → ℕ) :
    (total l f : ℝ) = ∑ i, (f (l.get i) : ℝ) := by
  have eq : total l f = ∑ i, f (l.get i) := by
    unfold total
    rw [← List.sum_ofFn,show (fun i => f (l.get i)) = f ∘ l.get from rfl,
      ← List.map_ofFn,List.ofFn_get]
  rw [eq,Nat.cast_sum]

theorem proportion (h : total l flag = 185) :
    share (assignment l) (empirical l) = 185 / (l.length : ℝ) := by
  have eq := totalReal l flag
  rw [h] at eq
  simp only [share,treatedMass,empirical,assignment,← Finset.mul_sum,← eq]
  push_cast
  ring

theorem columnReal (s : Col → ℕ) (f : Record → ℕ) (d : ℕ) (j : Col) :
    columns (features l s) (fun i => (f (l.get i) : ℝ) / d) j =
      (total l (fun r => r.feature j * f r) : ℝ) / (s j * (d : ℝ)) := by
  rw [totalReal,Finset.sum_div]
  simp only [columns,features,Nat.cast_mul,div_mul_div_comm]

def HasFloor (l : List Record) (s : Col → ℕ) (v : Fin l.length → ℝ) (δ : ℝ) :=
  (∀ i, assignment l i = 0 → δ ≤ v i) ∧
  (∀ i, assignment l i = 1 → v i = 0) ∧
  ∀ j, columns (features l s) v j =
    columns (features l s) (treatedMass (assignment l) (empirical l)) j /
      share (assignment l) (empirical l)

theorem floorFromInteger (length : l.length = 614) (count : total l flag = 185)
    (pos : 0 < den) (scale : ∀ j, 0 < s j)
    (checked : ∀ j, checkColumn l base den j = true) :
    HasFloor l s (weights l base den) ((base : ℝ)/den) := by
  have mass := proportion count
  have size : 0 < (l.length : ℝ) := by rw [length]; norm_num
  have denPos : 0 < (den : ℝ) := by exact_mod_cast pos
  refine ⟨?_,?_,?_⟩
  · intro i hi
    unfold weights
    cases h : (l.get i).treated
    · simp only [units,h,Bool.false_eq_true,ite_false]
      gcongr
      exact Nat.le_add_right _ _
    · simp [assignment,flag,h,-List.get_eq_getElem] at hi
  · intro i hi
    cases h : (l.get i).treated
    · simp [assignment,flag,h,-List.get_eq_getElem] at hi
    · simp [weights,units,h,-List.get_eq_getElem]
  intro j
  have scalePos : 0 < (s j : ℝ) := by exact_mod_cast scale j
  have mult : treatedMass (assignment l) (empirical l) =
      fun i => (flag (l.get i) : ℝ) / l.length := by
    funext i
    unfold treatedMass empirical assignment
    ring
  have exactEq := beq_iff_eq.mp (checked j)
  have fieldEq : (total l (fun r => r.feature j * units base r) : ℝ) * 185 =
      total l (fun r => r.feature j * flag r) * (den : ℝ) := by exact_mod_cast exactEq
  unfold weights
  rw [mult,mass,columnReal,columnReal]
  field_simp
  linarith

theorem rankFromInteger (scale : ∀ j, 0 < s j) {group : Bool} {b : RankWitness}
    (checked : checkRank l group b = true) :
    Spans (features l s) (if group then assignment l else 1 - assignment l) := by
  simp only [checkRank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq,List.sum_ofFn] at checked
  have factor : 0 < (b.factor : ℝ) := by exact_mod_cast checked.1
  let index := fun k => (⟨b.index k,(checked.2 k).1.1⟩ : Fin l.length)
  have get (k) : selected l b k = l.get (index k) := by
    simp [selected,List.getElem?_eq_getElem (checked.2 k).1.1,index]
  have mat (k j : Col) : ∑ i, (b.left k i : ℝ) * ((l.get (index i)).feature j : ℝ) =
      if k = j then (b.factor : ℝ) else 0 := by
    have eq := (checked.2 k).2 j
    simp only [get] at eq
    split <;> rename_i h
    · rw [ite_eq_left h] at eq
      exact_mod_cast eq
    · rw [ite_eq_right h] at eq
      exact_mod_cast eq
  intro d zero
  have vanish (i) : predictor (features l s) d (index i) = 0 := by
    apply zero
    have hi := (checked.2 i).1.2
    rw [get] at hi
    cases group <;> simp [assignment,flag,hi,-List.get_eq_getElem]
  funext k
  have eq : (∑ i, (b.left k i : ℝ) * predictor (features l s) d (index i)) = 0 := by simp [vanish]
  have rewrite (i j) : (b.left k i : ℝ) * (d j * features l s (index i) j) =
      d j / (s j : ℝ) * ((b.left k i : ℝ) * (l.get (index i)).feature j) := by
    unfold features
    ring
  simp only [predictor,Finset.mul_sum,rewrite] at eq
  rw [Finset.sum_comm] at eq
  simp only [← Finset.mul_sum,mat,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at eq
  have sk : 0 < (s k : ℝ) := by exact_mod_cast scale k
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_right factor.ne')).resolve_right sk.ne'


theorem certifiedModel (length : l.length = 614) (count : total l flag = 185)
    (scale : ∀ j, 0 < s j) (constant : (l.all fun r => r.feature 0 == s 0) = true)
    {tr co : RankWitness} (ht : checkRank l true tr = true) (hc : checkRank l false co = true)
    {v : Fin l.length → ℝ} {δ : ℝ} (pos : 0 < δ) (cert : HasFloor l s v δ) :
    Model (features l s) (assignment l) (empirical l) := by
  have mass : 0 < share (assignment l) (empirical l) := by
    rw [proportion count,length]
    norm_num
  have one : IPWRA.Includes (features l s) 1 := by
    refine ⟨Pi.single 0 1,?_⟩
    funext i
    have eq := beq_iff_eq.mp (List.all_eq_true.mp constant _ (l.get_mem i))
    have nz : (s 0 : ℝ) ≠ 0 := by exact_mod_cast (scale 0).ne'
    simp [predictor,Pi.single_apply,ite_mul,features,-List.get_eq_getElem,eq,nz]
  refine Model.ofBalance ?_ ?_ one mass (rankFromInteger scale ht) (rankFromInteger scale hc)
    (balanceFromFloor mass pos cert.1 cert.2.1 cert.2.2)
  · intro i
    unfold empirical
    rw [length]
    norm_num
  · intro i
    unfold assignment flag
    split <;> simp

def whiteControl (r : Record) := if r.treated then 0 else r.feature 4
def whiteTreated (r : Record) := r.feature 4 * flag r

theorem floorUpper (length : l.length = 614) (count : total l flag = 185)
    (white : s 4 = 1) (tr : total l whiteTreated = 18) (co : total l whiteControl = 281)
    {v : Fin l.length → ℝ} {δ : ℝ} (cert : HasFloor l s v δ) : δ ≤ 18/51985 := by
  have bound : (total l whiteControl : ℝ) * δ ≤ columns (features l s) v 4 := by
    rw [totalReal,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    cases h : (l.get i).treated
    · have lower := cert.1 i (by simp [assignment,flag,h,-List.get_eq_getElem])
      simp only [features,white,whiteControl,h,Bool.false_eq_true,ite_false,Nat.cast_one,div_one]
      exact mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)
    · have zero := cert.2.1 i (by simp [assignment,flag,h,-List.get_eq_getElem])
      simp [whiteControl,h,zero,-List.get_eq_getElem]
  have mult : treatedMass (assignment l) (empirical l) =
      fun i => (flag (l.get i) : ℝ) / l.length := by
    funext i
    unfold treatedMass empirical assignment
    ring
  unfold whiteTreated at tr
  rw [co,cert.2.2,mult,columnReal,tr,white,proportion count,length] at bound
  norm_num at bound
  linarith

end
end CausalEconometrics.Entropy.Lalonde
