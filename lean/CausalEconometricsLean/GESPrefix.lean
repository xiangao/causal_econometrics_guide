import CausalEconometricsLean.GESSink

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {W : Finset V} [DecidableEq V]

def join (g h : Graph V) (W : Finset V) : Graph V := fun u v => if v ∈ W then g u v else h u v

theorem joined [Fintype V] (dag : DAG g) (target : Ordered h t)
    (a : Closed g W) : DAG (join g h W) := by
  obtain ⟨r,ord⟩ := dag
  let M := Finset.univ.sup r
  have le (i) : r i ≤ M := Finset.le_sup (f := r) (Finset.mem_univ i)
  refine ⟨fun v => if v ∈ W then r v else M + 1 + t v,?_⟩
  intro i j e
  by_cases hj : j ∈ W
  · have p : g i j := by simpa [join,hj] using e
    have hi : i ∈ W := a p hj
    simpa [hi,hj] using ord p
  have p : h i j := by simpa [join,hj] using e
  have k := target p
  have f := le i
  simp only [if_neg hj]
  split <;> omega

theorem trim (fit : Fits g h t W) {A : Finset V} (sub : A ⊆ W)
    (ini : Initial A t) (a : Closed g A) : Fits (join g h A) h t A := by
  intro b bw x lt no
  obtain ⟨U,L,c,hx,hb,s,pos,neg,eq⟩ := fit (sub bw) lt no
  have same {i j} (hj : j ∈ A) : join g h A i j ↔ g i j := by simp [join,hj]
  refine ⟨U ∩ ↑A,L,?_,⟨hx,ini lt.le bw⟩,⟨hb,bw⟩,
    fun v hv => ⟨s hv,ini hv.1 bw⟩,pos,neg,?_⟩
  · intro i j e hj
    have p := (same hj.2).mp e
    exact ⟨c p hj.1,a p hj.2⟩
  intro v hv i j f k
  exact eq hv.1 (f.imp_right (same hv.2).mp) (k.imp_right (same hv.2).mp)

theorem dropLast (inj : Function.Injective t) (ini : Initial W t)
    (last : Last W t y) : Initial (W.erase y) t := by
  intro i j le hj
  obtain ⟨ne,jw⟩ := Finset.mem_erase.mp hj
  refine Finset.mem_erase.mpr ⟨?_,ini le jw⟩
  rintro rfl
  exact ne (inj (le_antisymm (last.2 jw) le))

theorem dropSink (a : Closed g W) (s : Sink g W y) : Closed g (W.erase y) := by
  intro i j e hj
  obtain ⟨_,jw⟩ := Finset.mem_erase.mp hj
  exact Finset.mem_erase.mpr ⟨fun eq => s jw (eq ▸ e),a e jw⟩

/-- At a common sink every incoming edge belongs to the target.
Pad the family by all the missing target parents. -/
theorem addLast (dag : DAG g) (inj : Function.Injective t) (last : Last W t y)
    (a : Closed g W) (fit : Fits g h t W) (fixed : Fixes g h W) :
    ∀ ⦃u v⦄, g u v → join g h (W.erase y) u v := by
  intro u v e
  unfold join
  split
  · exact e
  next out =>
    by_cases vw : v ∈ W
    · have vy : v = y := Classical.byContradiction fun ne => out (Finset.mem_erase.mpr ⟨ne,vw⟩)
      subst v
      have p := last.2 (a e last.1)
      obtain ⟨r,ord⟩ := dag
      have ne : t u ≠ t y := fun eq => (ord e).ne (congrArg r (inj eq))
      exact parentAtEnd fit last.1 (lt_of_le_of_ne p ne) le_rfl (.inr e) (.inl rfl)
    exact (fixed vw).mp e

end CausalEconometrics.Discovery.GES
