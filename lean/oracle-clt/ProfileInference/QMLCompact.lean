import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

/-- Approximate global optimization on a compact parameter space. A fixed
finite vector of statistics controls the objective along every subsequence. -/
theorem argmin {Θ S : Type} [TopologicalSpace Θ] [CompactSpace Θ]
    [FirstCountableTopology Θ] [TopologicalSpace S]
    (q : Θ → S → ℝ) (hq : Continuous (Function.uncurry q))
    {z : S} {θ : Θ} (hu : ∀ t, q t z ≤ q θ z → t = θ)
    {s : ℕ → S} (hs : Tendsto s atTop (𝓝 z))
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    {fit : ℕ → Θ} (hf : ∀ᶠ n in atTop, q (fit n) (s n) ≤ q θ (s n) + err n) :
    Tendsto fit atTop (𝓝 θ) := by
  by_contra h
  obtain ⟨A,hA,ha⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  choose f hge hn using frequently_atTop.mp ha
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨u,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fit ∘ f)
  have l := ht.comp hφ.tendsto_atTop
  have lhs := (hq.tendsto (u,z)).comp (hlim.prodMk_nhds (hs.comp l))
  have rhs := ((hq.tendsto (θ,z)).comp
    (tendsto_const_nhds.prodMk_nhds (hs.comp l))).add (he.comp l)
  simp only [Function.comp_def,Function.uncurry,add_zero] at lhs rhs
  have eq := hu u (le_of_tendsto_of_tendsto lhs rhs (l.eventually hf))
  subst u
  obtain ⟨n,hmem⟩ := (hlim.eventually (eventually_mem_set.mpr hA)).exists
  exact hn (φ n) hmem

end
end CausalEconometrics.EventQML
