import InfinitaryCombinatorics.PCF.SpectralTraceSequence

/-!
# All nonprincipal readings of the chosen axis are equal

Failure of the very same diagonal test forces the true rank of
every free ultrafilter containing the range.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- The original coordinates witnessing the top are retained.
Only the test intersection is recomputed at each finite stage. -/
theorem TerminalTrace.free_axis (h : TerminalTrace a S μ ν)
    (hr : ∀ i, (a i).IsRegular) (bad : ¬ DiagonalExit a S ν) :
    ∃ e : ℕ → I, range e ⊆ S ∧
      (∀ U : Ideal I, U.IsUltrafilterDual → (∀ i, U ≠ Ideal.excludePoint i) →
        ¬ U.Small (· ∈ (range e)) → HasTrueCofinality (frame a U) (length ν)) ∧
      ∀ V : Ideal I, V.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le V →
        HasTrueCofinality (frame a V) (length ν) := by
  unfold DiagonalExit at bad
  push Not at bad
  obtain ⟨F,tests,missing⟩ := bad
  obtain ⟨U,hu,pos,tc⟩ := h.2.2.1
  have hits (i) (hi : i ∈ S) : U.Eventually (· ∈ (F i)) := by
    by_contra neg
    exact (tests i hi).1 ν (tests i hi).2 ⟨U,hu,neg,tc⟩
  obtain ⟨e,sub,tail⟩ := spectral_trace_sequence hu
    ((hu.small_or_compl_small _).resolve_left pos) F hits
  have val (V : Ideal I) (hv : V.IsUltrafilterDual) (p : ¬ V.Small (· ∈ (range e)))
      (seen : ∀ i ∈ range e, ¬ V.Small (· ∈ (F i))) :
      HasTrueCofinality (frame a V) (length ν) := by
    obtain ⟨ρ,_,v⟩ := ultra_tcf_indexed hr hv
    by_cases eq : ρ = ν
    · exact eq ▸ v
    have vis : OnSupport a S ρ := OnSupport.mono ⟨V,hv,p,v⟩ sub
    have l := (h.2.2.2.2.1 _ vis eq).trans h.2.1
    exact (missing _ l (OnSupport.mono (show OnSupport a (range e) ρ from ⟨V,hv,p,v⟩)
      (fun i hi => ⟨sub hi,V,hv,seen i hi,v⟩))).elim
  refine ⟨e,sub,fun V hv np p => val V hv p (spectral_trace_large hv tail np p),?_⟩
  intro V hv le
  apply val V hv
  · apply (hv.small_iff_not_eventually _).not.mpr
    exact not_not.mpr (le _ ((Ideal.finiteSet ℕ).eventually_of_forall (P := fun n =>
      e n ∈ range e) fun n => mem_range_self n))
  rintro _ ⟨m,rfl⟩
  apply (hv.small_iff_not_eventually _).not.mpr
  apply not_not.mpr
  apply le
  exact (Set.finite_le_nat m).subset fun n neg => le_of_not_gt fun lt => neg (tail m n lt)

/-- Upgrade the common reading to the trace ideal itself. On the
sequence, a lower-spectrum error and the complement of a top generator
are both finite, as witnessed by extending any positive trace. -/
theorem spectral_trace_tcf {e : ℕ → I}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (all : ∀ V : Ideal I, V.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le V →
      HasTrueCofinality (frame a V) (length ν)) :
    HasTrueCofinality (frame a ((Ideal.finiteSet ℕ).pushforward e)) (length ν) := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have finite (T : Set I) (miss : ¬ OnSupport a T ν) : K.Small (· ∈ T) := by
    by_contra large
    obtain ⟨V,hv,le,pos⟩ := (SetIdeal.positive_iff_ultra K T).mp large
    exact miss ⟨V,hv,(hv.small_iff_not_eventually _).not.mpr (not_not.mpr pos),all V hv le⟩
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  apply ((hB.generates ν).tcf_of_eventually hr hp
    (Ideal.finiteSet_isProper.pushforward e) _ _).2
  · intro T ht
    apply finite {i | T i}
    rintro ⟨V,hv,pos,tc⟩
    exact (lt_irrefl ν) ((cofBelow_iff a tc ν).mp (ht V hv pos))
  apply finite (B ν)ᶜ
  rintro ⟨V,hv,pos,tc⟩
  exact pos ((hv.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB.generates _) hv tc))

end InfinitaryCombinatorics.PCF
