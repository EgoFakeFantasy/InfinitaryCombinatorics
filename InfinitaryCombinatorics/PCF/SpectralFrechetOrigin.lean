import InfinitaryCombinatorics.PCF.SpectralTraceIncreasing

/-!
# Origins on the original factors, with the finite ideal

The factors must be taken strictly increasingly from the original
array. Neither new factors below the same singular cardinal nor
an arbitrary extension of the finite ideal are allowed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A true Fréchet axis from the given family at the given limit. -/
def FrechetOrigin (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  μ.IsSingular ∧ μ < ν ∧ ν.IsRegular ∧ ∃ f : ℕ → I, StrictMono (a ∘ f) ∧
    (∀ n, a (f n) < μ) ∧ (∀ θ < μ, ∃ n, θ < a (f n)) ∧
    HasTrueCofinality (frame a ((Ideal.finiteSet ℕ).pushforward f)) (length ν)

theorem DemandLevel.origin (h : DemandLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) : FrechetOrigin a μ ν :=
  ⟨h.1.terminal.choose_spec.1,h.1.terminal.choose_spec.2.1,
    (h.1.terminal.possible hr).1,h.increasing_axis hr hp sep⟩

/-- On any subrange, a reading different from the true value
of the axis is principal at a coordinate of the subrange. -/
theorem frechet_axis_raw (hr : ∀ i, (a i).IsRegular) (reg : ν.IsRegular)
    {f : ℕ → I}
    (tc : HasTrueCofinality (frame a ((Ideal.finiteSet ℕ).pushforward f)) (length ν))
    (sub : S ⊆ range f) (seen : OnSupport a S θ) (ne : θ ≠ ν) :
    ∃ i ∈ S, a i = θ := by
  classical
  obtain ⟨U,hu,pos,ht⟩ := seen
  by_cases fixed : ∃ i, U = Ideal.excludePoint i
  · obtain ⟨i,rfl⟩ := fixed
    exact ⟨i,not_not.mp pos,unique_tcf _ (principal_tcf _ hr i) ht⟩
  have le : ((Ideal.finiteSet ℕ).pushforward f).Le U := by
    intro T sm
    have e : Set.Finite (f '' {n | T (f n)}) := Set.Finite.image f sm
    have cap := hu.finset_small_of_forall_ne_excludePoint (not_exists.mp fixed) e.toFinset
    have away := (hu.small_or_compl_small (· ∈ S)).resolve_left pos
    apply U.subset_small (U.union_small away cap)
    intro i ti
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨n,rfl⟩ := sub (not_not.mp h)
    exact e.mem_toFinset.mpr ⟨n,ti,rfl⟩
  obtain ⟨v⟩ := strict_scale_of_tcf hr tc reg
  exact (ne (unique_tcf _ ht (tcf_of_scale a reg
    ((v.withLargerIdeal U le).toScale hu.isProper)))).elim

end InfinitaryCombinatorics.PCF
