import InfinitaryCombinatorics.PCF.SpectralContacts

/-!
# Reading the rank of the first projection

Meeting every representative of a rank pins down the true cofinality.
The same contact ultrafilter also supplies both the width and the exact
return for every positive pair relation.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Meeting all the generators at a specified possible rank determines
the actual true cofinality modulo an ultrafilter. -/
theorem ultra_tcf_of_hitting_generators (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hν : ∃ T, Generates a ν T)
    {U : Ideal I} (hu : U.IsUltrafilterDual)
    (hit : ∀ T, Generates a ν T → ¬ U.Small (· ∈ T)) :
    HasTrueCofinality (frame a U) (length ν) := by
  obtain ⟨T,ht⟩ := hν
  obtain ⟨ρ,hρ,hc⟩ := ultra_tcf_indexed hr hu
  have low : ρ ≤ ν := Order.lt_succ_iff.mp
    ((below_iff_onSupport hr).mp ht.small ρ ⟨U,hu,hit T ht,hc⟩)
  rcases low.eq_or_lt with rfl|lt
  · exact hc
  obtain ⟨B,hB⟩ := progressive_generator hr hp (show Possible a ρ from ⟨hρ,U,hu,hc⟩)
  have rest : Generates a ν (T \ B) := ht.replace
    ((belowIdeal a _).subset_small (below_mono a (Order.succ_le_of_lt lt) _ hB.small)
      (fun _ h => by_contra fun e => h.2 ⟨h.1,e⟩))
    ((belowIdeal a _).subset_small ht.small diff_subset)
  exact (hB.not_on_compl hr hp
    ⟨U,hu,fun p => hit _ rest (U.subset_small p fun _ h => h.2),hc⟩).elim

variable {Z : Ideal (I × X)} {hμ : ℵ₀ ≤ μ} {hν : ∃ T, Generates a ν T}

/-- Width for the genuine label image, with no injectivity hypothesis. -/
theorem spectralContactIdeal.width
    (he : Ideal.Le (spectralContactIdeal a b hμ hν Λ) Z)
    {R : Set (I × X)} (pos : ¬ Z.Small (· ∈ R))
    {T : Set I} (ht : Generates a ν T) :
    lift.{u+1} μ ≤ #(b '' {x | b x ∈ Λ ∧ OnSupport a {i | (i,x) ∈ R ∧ i ∈ T} (b x)}) := by
  by_contra! lt
  exact pos (he _ ⟨_,ht,_,lt,fun x h p => ⟨x,⟨h,p⟩,rfl⟩⟩)

/-- The first projection really has the prescribed cofinality. -/
theorem spectralContactIdeal.first (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i)
    (he : Ideal.Le (spectralContactIdeal a b hμ hν Λ) Z) (hz : Z.IsUltrafilterDual) :
    HasTrueCofinality (frame a (Z.pushforward Prod.fst)) (length ν) := by
  apply ultra_tcf_of_hitting_generators hr hp hν (hz.pushforward Prod.fst)
  intro T ht p
  apply hz.not_small_and_compl_small (fun z => z.1 ∈ T)
  refine ⟨p,he _ ⟨_,ht,∅,?_,?_⟩⟩
  · rw [mk_eq_zero_iff.mpr (by infer_instance)]
    have hω : ℵ₀ ≤ lift.{u+1} μ := by simpa only [lift_aleph0] using lift_le.{u+1}.mpr hμ
    exact aleph0_pos.trans_le hω
  rintro _ _ ⟨U,_,h,_⟩
  exact (h (U.subset_small U.empty_small fun _ e => (e.1 e.2).elim)).elim

/-- Every positive restriction has a small return using only labels
that support their own actual vertical fibres. -/
theorem spectralContactIdeal.returns
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hi : ℵ₀ ≤ #I) (hb : ∀ x, Possible a (b x)) (hn : Possible a ν)
    (he : Ideal.Le (spectralContactIdeal a b hμ hν Λ) Z)
    {R : Set (I × X)} (pos : ¬ Z.Small (· ∈ R)) :
    SmallOn b #I {x | b x ∈ Λ ∧ OnSupport a {i | (i,x) ∈ R} (b x)} ν := by
  apply (smallOn_iff_meets_generators hr hp hi hb hn _).mpr
  intro T ht
  by_contra! none
  apply pos
  refine he _ ⟨_,ht,∅,?_,?_⟩
  · rw [mk_eq_zero_iff.mpr (by infer_instance)]
    have hω : ℵ₀ ≤ lift.{u+1} μ := by simpa only [lift_aleph0] using lift_le.{u+1}.mpr hμ
    exact aleph0_pos.trans_le hω
  intro x h p
  exact (none x ⟨h,p.mono fun _ q => q.1⟩ (p.mono fun _ q => q.2)).elim

end InfinitaryCombinatorics.PCF
