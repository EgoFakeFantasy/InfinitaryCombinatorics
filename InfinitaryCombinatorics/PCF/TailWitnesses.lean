import InfinitaryCombinatorics.PCF.LocalGeneratorCompactness
import InfinitaryCombinatorics.PCF.GammaNoHoles

/-!
# Reflecting tail cofinalities onto small supports

A tail cofinality is witnessed by one ideal which must simultaneously
see the support and all tails of the labels. Recording both conditions
on this one witness lets us compress a list of such cofinalities by
testing the union of their chosen supports. Compare Shelah, Sh:E12,
Note 6.12, on changing the width of a pseudopower.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal PcfProject Set
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {S T : Set I} {μ σ θ ν : Cardinal.{u}}

/-- A σ-complete true cofinality on the support S, modulo an ideal
containing all the bounded initial pieces of the labels below μ. -/
def TailWitness (a : I → Cardinal.{u}) (S : Set I) (μ σ ν : Cardinal.{u}) : Prop :=
  ν.IsRegular ∧ ∃ J : Ideal I, J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
    J.Eventually (· ∈ S) ∧ (∀ ξ < μ, J.Eventually fun i => ξ < a i) ∧
    HasTrueCofinality (frame a J) (length ν)

theorem TailWitness.completeOn (h : TailWitness a S μ σ ν)
    {ξ : Cardinal.{u}} (hξ : ξ < μ) (hc : ∀ i ∈ S, ξ < a i → i ∈ T) :
    CompleteOn a T σ ν := by
  obtain ⟨hr,J,hj,hs,he,hl,hν⟩ := h
  exact ⟨hr,J,hj,hs,J.eventually_mono (J.eventually_and he (hl ξ hξ))
    (fun i hi => hc i hi.1 hi.2),hν⟩

theorem TailWitness.representable (h : TailWitness a S μ σ ν)
    (hm : μ.IsSingular) (ht : θ < μ) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, a i < μ) (hS : #S ≤ θ) :
    GammaRepresentable μ (Order.succ θ) σ ν := by
  obtain ⟨hv,K,hk,hc,he,hl,htcf⟩ := h
  obtain ⟨hj,hj'⟩ := restrict_tcf hr hk hv htcf he
  refine GammaRepresentable.of_product hm (Order.succ_le_iff.mpr ht)
    (Order.lt_succ_iff.mpr hS) (fun i : S => hr i.val) (fun i => ha i.val)
    hj (complete_restrict hc S) ?_ hv hj'
  intro ξ hξ
  apply K.subset_small (hl _ hξ)
  rintro _ ⟨i,rfl,hi⟩
  exact hi

/-- Select the label before choosing its generator. Every generator
at it is positive for the original ideal. -/
theorem tailWitness_of_positive (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hc : SetIdeal.CompleteBelow J σ) (ht : ∀ ξ < μ, J.Eventually fun i => ξ < a i)
    (hn : ¬ J.Small (· ∈ S)) :
    ∃ ν, TailWitness a S μ σ ν ∧ ∀ B, Generates a ν B → ¬ J.Small (· ∈ B) := by
  obtain ⟨R,ν,hR,hpos,hν,_,⟨v⟩⟩ := local_pcf hr hp hn
  have hj := (J.localize_isProper_iff (· ∈ R)).mpr hpos
  have hscale := tcf_of_scale a hν (v.toScale hj)
  refine ⟨ν,⟨hν,_,hj,complete_localize hc R,
    J.subset_small J.empty_small (fun _ h => h.1 (hR h.2)),
    fun ξ hξ => J.le_localize (· ∈ R) _ (ht ξ hξ),hscale⟩,fun B hg hb => ?_⟩
  have hev := hg.eventually_of_tcf hr hp hν hscale
  exact hj ((J.localize (· ∈ R)).subset_small ((J.localize (· ∈ R)).union_small
    (J.le_localize (· ∈ R) _ hb) hev) (fun i _ => or_iff_not_imp_right.mpr not_not.mp))

/-- Any unbounded set of coordinates sees a label on a support of
size at most cf μ, with ideals of every required completeness up to cf μ. -/
theorem tailWitness_of_cofinal (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hσ : σ ≤ μ.ord.cof) (hs : ∀ ξ < μ, ∃ i ∈ S, ξ < a i) :
    ∃ T ⊆ S, #T ≤ μ.ord.cof ∧ ∃ ν, TailWitness a T μ σ ν := by
  obtain ⟨R,c,hR,hf,_⟩ := singular_factors hm
  choose p hmem hhigh using fun r => hs _ (hf.below r)
  let K := boundedTags a hm.pos
  have hn : ¬ K.Small (· ∈ (range p)) := by
    rintro ⟨ξ,hξ,hb⟩
    obtain ⟨r,h⟩ := hf.tend _ hξ
    exact ((h r le_rfl).trans (hhigh r)).not_ge (hb (p r) (mem_range_self r))
  have ht (ξ) (hξ : ξ < μ) : K.Eventually fun i => ξ < a i :=
    ⟨ξ,hξ,fun _ hi => le_of_not_gt hi⟩
  obtain ⟨ν,hν,_⟩ := tailWitness_of_positive hr hp (boundedTags_complete hm.pos hσ) ht hn
  exact ⟨range p,range_subset_iff.mpr hmem,mk_range_le.trans_eq hR,ν,hν⟩

end InfinitaryCombinatorics.PCF
