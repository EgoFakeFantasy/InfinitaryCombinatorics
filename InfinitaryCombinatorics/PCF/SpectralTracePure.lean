import InfinitaryCombinatorics.PCF.SpectralTraceAxis

/-!
# The strict lower spectrum consists only of coordinates

On a least charged occurrence, the axis retains its singular limit.
The proof uses the original failed tests on all coordinates; no
alteration of the tests on their new domains is required.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A pure countable range with its original limit and its true
Fréchet value, computed on the original family. -/
theorem DemandLevel.pure_axis (h : DemandLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) :
    ∃ e : ℕ → I, TerminalTrace a (range e) μ ν ∧ ¬ DiagonalExit a (range e) ν ∧
      (∀ ρ, OnSupport a (range e) ρ → ρ ≠ ν → ∃ i ∈ range e, a i = ρ) ∧
      HasTrueCofinality (frame a ((Ideal.finiteSet ℕ).pushforward e)) (length ν) ∧
      ∀ U : Ideal I, U.IsUltrafilterDual → (∀ i, U ≠ Ideal.excludePoint i) →
        ¬ U.Small (· ∈ (range e)) → HasTrueCofinality (frame a U) (length ν) := by
  obtain ⟨S,t,blocked⟩ := h.1
  obtain ⟨e,sub,nonpr,all⟩ := t.free_axis hr blocked
  let K := (Ideal.finiteSet ℕ).pushforward e
  have proper : K.IsProper := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨V,hv,le⟩ := exists_ultrafilterDual_ideal_extending _ proper
  have pos : ¬ V.Small (· ∈ (range e)) := by
    intro sm
    exact hv.not_small_and_compl_small _ ⟨sm,le _ ((Ideal.finiteSet ℕ).eventually_of_forall
      (P := fun n => e n ∈ range e) fun n => mem_range_self n)⟩
  have top : OnSupport a (range e) ν := ⟨V,hv,pos,all V hv le⟩
  have stop : ¬ DiagonalExit a (range e) ν := fun q => blocked (q.mono sub)
  have no (i) (v : i ∈ range e) := t.2.2.2.1 i (sub v)
  have bound (ρ) (p : OnSupport a (range e) ρ) (ne : ρ ≠ ν) :=
    t.2.2.2.2.1 _ (p.mono sub) ne
  refine ⟨e,⟨t.1,t.2.1,top,no,bound,?_⟩,stop,?_,spectral_trace_tcf hr hp all,nonpr⟩
  · intro θ lt
    obtain ⟨ρ,l,u,p⟩ := h.between hr hp sep top no stop lt
    exact ⟨ρ,l,bound _ p u.ne,p⟩
  rintro ρ ⟨U,hu,p,tc⟩ ne
  by_cases fixed : ∃ i, U = Ideal.excludePoint i
  · obtain ⟨i,rfl⟩ := fixed
    exact ⟨i,not_not.mp p,unique_tcf _ (principal_tcf _ hr i) tc⟩
  exact (ne (unique_tcf _ tc (nonpr U hu (not_exists.mp fixed) p))).elim

end InfinitaryCombinatorics.PCF
