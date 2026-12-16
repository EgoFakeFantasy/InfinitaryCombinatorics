import InfinitaryCombinatorics.PCF.SpectralReturns

/-!
# A joint ultrafilter obstruction

Fix *one* ultrafilter on the raw domain times an enumeration of the
actual spectrum. It has uniformly large neighbourhoods on both
projections. On every restriction, even to a nonrectangular set of
pairs, one still recovers the original cofinality using a small list
of strictly smaller possible cofinalities.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {Z : Ideal (I × X)} {τ μ : Cardinal.{u}}

/-- Positive intersections with a given pair relation still occur
at the intended vertical cofinality for almost every label. -/
theorem spectralPairIdeal.slices (hz : Z.IsUltrafilterDual)
    (he : Ideal.Le (spectralPairIdeal a b) Z) {R : Set (I × X)}
    (hr : ¬ Z.Small (· ∈ R)) :
    (Z.pushforward Prod.snd).Eventually fun x => OnSupport a {i | (i,x) ∈ R} (b x) := by
  let W := {z : I × X | z ∈ R ∧ ¬ OnSupport a {i | (i,z.2) ∈ R} (b z.2)}
  have hw : (spectralPairIdeal a b).Small (· ∈ W) := by
    apply spectralPairIdeal.vertical
    rintro x ⟨U,hu,hn,ht⟩
    have hh : OnSupport a {i | (i,x) ∈ R} (b x) :=
      ⟨U,hu,fun h => hn (U.subset_small h fun _ hi => hi.1),ht⟩
    exact hn (U.subset_small U.empty_small fun _ hi => (hi.2 hh).elim)
  exact Z.subset_small (Z.union_small (he _ hw)
    ((hz.small_or_compl_small (· ∈ R)).resolve_left hr)) fun z h =>
    or_iff_not_imp_right.mpr fun e => ⟨not_not.mp e,h⟩

theorem spectralPairIdeal.first (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (he : Ideal.Le (spectralPairIdeal a b) Z) :
    Ideal.Le (spectralIdeal hr hp) (Z.pushforward Prod.fst) := by
  intro S hs
  obtain ⟨C,_,hc,hx⟩ := HasSpectralSystem.extend_rows (S := (setOf S)) hr hp hs
  have ht : SpectralExpansionBound a b (C ∘ b) := by
    intro ν hv
    obtain ⟨T,hT⟩ := progressive_generator hr hp hv
    refine ⟨_,hT,(belowIdeal a _).subset_small (hx _ _ hT.small) ?_⟩
    rintro i ⟨x,hw,hi⟩
    exact ⟨b x,hw,hi⟩
  apply he
  refine ⟨_,ht.transfer hr hp hb,?_⟩
  intro x ho
  obtain ⟨T,hT⟩ := progressive_generator hr hp (hb x)
  apply (support_test hr hp hT).mp ho
  exact (belowIdeal a _).subset_small (hc _ (· ∈ T) hT.small) fun _ hi =>
    ⟨⟨hi.2,hi.1.1⟩,hi.1.2⟩

theorem spectralPairIdeal.slice_size (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hz : Z.IsUltrafilterDual) (he : Ideal.Le (spectralPairIdeal a b) Z)
    (ht : ∀ ξ < μ, (Z.pushforward Prod.fst).Eventually (· ∈ {i | ξ < a i}))
    {R : Set (I × X)} (hR : ¬ Z.Small (· ∈ R)) :
    lift.{u+1} μ ≤ #(b '' {x | OnSupport a {i | (i,x) ∈ R} (b x)}) := by
  classical
  let D := {x | OnSupport a {i | (i,x) ∈ R} (b x)}
  have hd : (Z.pushforward Prod.snd).Eventually (· ∈ D) := spectralPairIdeal.slices hz he hR
  by_contra! hn
  obtain ⟨ξ,hξ,hl⟩ := lt_lift_iff.mp hn
  let S := {i | ξ < a i}
  have hS : (range (fun i : S => a i.val) ∩ Iic ξ).Finite := by
    refine Set.finite_empty.subset ?_
    rintro _ ⟨⟨i,rfl⟩,h⟩
    change a i.val ≤ ξ at h
    exact (show ξ < a i.val from i.property).not_ge h
  have sub : {ν | ν ∈ b '' D ∧ OnSupport a S ν} ⊆ b '' D := fun _ h => h.1
  have hs := spectralPairIdeal.rectangle (b := b) (S := S) (D := D) hr hp hb hS
    ((mk_le_mk_of_subset sub).trans hl.ge)
  exact (hz.small_iff_not_eventually _).mp (he _ hs) (Z.eventually_and (ht ξ hξ) hd)

/-- A single ultrafilter on pairs, shared by both size and return
conclusions, independent of the choice of transfer families. -/
theorem spectralPairIdeal.obstruction [Infinite I]
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hf : ∀ τ, Possible a τ → τ ∈ range b)
    (hn : ¬ ∃ C, SpectralSystem a b C) :
    ∃ (Z : Ideal (I × X)) (μ τ : Cardinal.{u}),
      Z.IsUltrafilterDual ∧ Ideal.Le (spectralPairIdeal a b) Z ∧
      HasTrueCofinality (frame a (Z.pushforward Prod.fst)) (length τ) ∧
      GammaRepresentable μ (Order.succ #I) ℵ₀ τ ∧ ℵ_ μ.ord = μ ∧
      Z.Eventually (fun z => a z.1 < μ ∧ a z.1 < b z.2 ∧ b z.2 < τ) ∧
      (∀ ξ < μ, Z.Eventually (fun z => ξ < a z.1)) ∧
      ∀ R : Set (I × X), ¬ Z.Small (· ∈ R) →
        lift.{u+1} μ ≤ #(b '' {x | OnSupport a {i | (i,x) ∈ R} (b x)}) ∧
        SmallOn b #I {x | b x < τ ∧ OnSupport a {i | (i,x) ∈ R} (b x)} τ := by
  obtain ⟨Z,hz,he⟩ := exists_ultrafilterDual_ideal_extending _
    ((spectralPairIdeal_proper_iff hr hp hb hf).mpr hn)
  have hu := hz.pushforward (Prod.fst : I × X → I)
  have hu' := spectralPairIdeal.first hr hp hb he
  obtain ⟨τ,hτ,hc⟩ := ultra_tcf_indexed hr hu
  obtain ⟨μ,hμ,ht,hg⟩ := singular_cut_of_light_fibres hr hp hu hτ hc
    (spectralIdeal_light hr hp hu')
  have he' := spectralPairIdeal.strict hr hp hb hz he hc
  refine ⟨Z,μ,τ,hz,he,hc,hg,spectralIdeal_fixed hr hp hu hu' hg.1 hμ ht,
    Z.eventually_and hμ he',ht,fun R hR =>
      ⟨spectralPairIdeal.slice_size hr hp hb hz he ht hR,?_⟩⟩
  apply spectralPairIdeal.returns hr hp hb hz he hc (aleph0_le_mk _)
  have hv := hz.pushforward (Prod.snd : I × X → X)
  have hl : (Z.pushforward Prod.snd).Eventually (fun x => b x < τ) :=
    Z.eventually_mono he' fun _ h => h.2
  exact fun h => (hv.small_iff_not_eventually _).mp h
    ((Z.pushforward Prod.snd).eventually_and hl (spectralPairIdeal.slices hz he hR))

end InfinitaryCombinatorics.PCF
