import InfinitaryCombinatorics.PCF.SpectralTerminal

/-!
# Simultaneous exits from an unsplit family

On a terminal restriction the failure set of one unsplit test
that sees the top has maximum strictly below the singular limit.
No completeness of an original ideal is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- One unsplit test leaves only a bounded residual spectrum. -/
theorem TerminalTrace.residual (h : TerminalTrace a S μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (us : UnsplitSpectrum a T) (hit : OnSupport a T ν) :
    ∃ θ < μ, ∀ ρ, OnSupport a S ρ → θ < ρ → OnSupport a T ρ := by
  have no : ¬ OnSupport a (S \ T) ν := fun q => us _ hit (q.mono (fun _ t => t.2))
  have bound : ∃ θ < μ, ∀ ρ, OnSupport a (S \ T) ρ → ρ ≤ θ := by
    rcases (S \ T).eq_empty_or_nonempty with e|ne
    · rw [e]
      refine ⟨0,aleph0_pos.trans_le h.1.aleph0_le,?_⟩
      rintro ρ ⟨U,_,p,_⟩
      exact (p U.empty_small).elim
    obtain ⟨θ,t,cap,_⟩ := support_maximum hr hp ne
    exact ⟨θ,h.2.2.2.2.1 _ (t.mono diff_subset) (fun e => no (e ▸ t)),cap⟩
  obtain ⟨θ,l,c⟩ := bound
  refine ⟨θ,l,fun ρ q high => ?_⟩
  exact ((q.split T).resolve_right fun p => high.not_ge (c _ p)).mono inter_subset_right

/-- One cutoff works simultaneously for fewer than the cofinality
many tests, regardless of the cardinality of the ambient row set. -/
theorem TerminalTrace.cover (h : TerminalTrace a S μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {F : X → Set I} {D : Set X} (width : #D < μ.ord.cof)
    (us : ∀ z ∈ D, UnsplitSpectrum a (F z)) (hit : ∀ z ∈ D, OnSupport a (F z) ν) :
    ∃ θ < μ, ∀ ρ, OnSupport a S ρ → θ < ρ → ∀ z ∈ D, OnSupport a (F z) ρ := by
  choose c below pay using fun z : D => h.residual hr hp (us _ z.property) (hit _ z.property)
  refine ⟨⨆ z, c z,iSup_lt_of_lt_cof_ord width below,fun ρ q high z hz => ?_⟩
  exact pay ⟨z,hz⟩ _ q ((le_ciSup (f := c) ⟨μ,forall_mem_range.mpr
    fun z => (below z).le⟩ ⟨z,hz⟩).trans_lt high)

end InfinitaryCombinatorics.PCF
