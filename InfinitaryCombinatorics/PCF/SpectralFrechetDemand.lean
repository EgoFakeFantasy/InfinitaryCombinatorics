import InfinitaryCombinatorics.PCF.SpectralFrechetOrigin

/-!
# Every true original Fréchet axis incurs a demand

For each coordinate omit that single point from a generator for
the top. The coordinate itself cannot appear through its test.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- One may avoid the given coordinate even while requiring that
all labels seen on the remaining row are unsplit. -/
theorem unsplit_test_avoiding (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (live : Possible a ν) (i : I) (ne : a i ≠ ν) :
    ∃ T, UnsplitSpectrum a T ∧ OnSupport a T ν ∧ ¬ OnSupport a T (a i) := by
  obtain ⟨S,gs⟩ := progressive_generator hr hp live
  have sub : S \ {i} ⊆ S := diff_subset
  have cut : Generates a ν (S \ {i}) := by
    apply generator_of_ultra hr hp ((belowIdeal a _).subset_small gs.small sub)
    intro U hu ht small
    have free : U ≠ Ideal.excludePoint i := by
      rintro rfl
      exact ne (unique_tcf _ (principal_tcf _ hr i) ht)
    apply ultra_generator hr hp gs hu ht
    apply U.subset_small (U.union_small small
      (hu.singleton_small_of_ne_excludePoint free))
    exact fun _ p => or_iff_not_imp_right.mpr fun e => ⟨p,e⟩
  obtain ⟨T,⟨incl,gt⟩,uns⟩ := cut.unsplit_subset hr hp
  obtain ⟨_,U,hu,hc⟩ := live
  refine ⟨_,uns,⟨U,hu,ultra_generator hr hp gt hu hc,hc⟩,fun q => uns _ q ?_⟩
  exact subset_pcfClosure hr Tᶜ fun p => (incl p).2 rfl

/-- The obstruction is already present on this very sequence. -/
theorem FrechetOrigin.demand (h : FrechetOrigin a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    DiagonalDemand a μ ν := by
  classical
  obtain ⟨sing,lt,reg,f,_,lo,cof,tc⟩ := h
  obtain ⟨V,hv,le⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper.pushforward f)
  have pos : ¬ V.Small (· ∈ (range f)) := by
    intro sm
    exact hv.not_small_and_compl_small _ ⟨sm,le _ ((Ideal.finiteSet ℕ).eventually_of_forall
      (P := fun n => f n ∈ range f) fun n => mem_range_self n)⟩
  obtain ⟨v⟩ := strict_scale_of_tcf hr tc reg
  have cv := tcf_of_scale a reg ((v.withLargerIdeal V le).toScale hv.isProper)
  have small (i) (m : i ∈ range f) : a i < μ := by
    obtain ⟨n,rfl⟩ := m
    exact lo n
  have no (i) (m : i ∈ range f) := ((small i m).trans lt).ne
  refine ⟨range f,⟨sing,lt,⟨V,hv,pos,cv⟩,no,?_,?_⟩,?_⟩
  · intro ρ hit ne
    obtain ⟨i,m,rfl⟩ := frechet_axis_raw hr reg tc Subset.rfl hit ne
    exact small i m
  · intro ρ l
    obtain ⟨n,w⟩ := cof _ l
    exact ⟨_,w,lo n,subset_pcfClosure hr (range f) (mem_range_self n)⟩
  intro exit
  choose T us seen off using fun i : range f =>
    unsplit_test_avoiding hr hp (show Possible a ν from ⟨reg,V,hv,cv⟩) i.val (no _ i.property)
  let F (i) := if m : i ∈ range f then T ⟨i,m⟩ else ∅
  obtain ⟨ρ,l,p⟩ := exit F fun i hi => by
    simp only [F,dif_pos hi]
    exact ⟨us _,seen _⟩
  obtain ⟨i,⟨m,t⟩,rfl⟩ := frechet_axis_raw
    (S := {i ∈ range f | OnSupport a (F i) ρ}) hr reg tc (fun _ q => q.1) p l.ne
  simp only [F,dif_pos m] at t
  exact off ⟨i,m⟩ t

end InfinitaryCombinatorics.PCF
