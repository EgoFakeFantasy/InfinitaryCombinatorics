import InfinitaryCombinatorics.PCF.GammaDichotomy
import InfinitaryCombinatorics.PCF.CompleteSpectrum

/-!
# Eventual Γ-closure and pcf-inaccessibility

Eisworth, *The Pseudopower Dichotomy*, Lemma 3.1.3. We make the size
condition |A| < θ used in the proof explicit. We also give a fixed-cut
form, and a test using just the single target μ⁺. The latter does not
require a prior assumption that any pseudopower is attained.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {J : Ideal I}
  {μ η ξ θ σ τ : Cardinal.{u}}

/-- Transfer along a label-preserving map with small fibres. -/
theorem CompletePossible.map (h : CompletePossible a σ τ) (p : I → X)
    (eq : ∀ i, a i = b (p i)) (hr : ∀ x, (b x).IsRegular)
    (hf : ∀ x, #{i // p i = x} < b x) : CompletePossible b σ τ := by
  obtain ⟨ht,J,hj,hc,h⟩ := h
  exact ⟨ht,_,hj.pushforward p,complete_pushforward hc p,
    tcf_pushforward_of_small_fibres p eq hr hf hj ht h⟩

/-- Remove repetitions without changing the set of labels or increasing
the size. The quotient stays in the universe of the index type. -/
theorem CompletePossible.distinct (h : CompletePossible a σ τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ (X : Type u) (b : X → Cardinal.{u}), #X ≤ #I ∧ Function.Injective b ∧
      range b = range a ∧ CompletePossible b σ τ := by
  let X := Quotient (Setoid.ker a)
  let p : I → X := Quotient.mk _
  let b : X → Cardinal.{u} := Quotient.lift a fun _ _ h => h
  have he : Function.Surjective p := Quotient.mk_surjective
  have hb : Function.Injective b := by
    intro x y
    obtain ⟨i,rfl⟩ := he x
    obtain ⟨j,rfl⟩ := he y
    exact fun e => Quotient.sound e
  refine ⟨X,b,mk_le_of_surjective he,hb,?_,h.map p (fun _ => rfl) ?_ ?_⟩
  · exact (he.range_comp b).symm
  · intro x
    obtain ⟨i,rfl⟩ := he x
    exact hr i
  · intro x
    obtain ⟨i,rfl⟩ := he x
    exact (mk_subtype_le _).trans_lt (hp i)

/-- Every bounded set of fewer than θ regulars above ξ has all of its
σ-complete possible cofinalities below μ. -/
def GammaInaccessibleBeyond (μ θ σ ξ : Cardinal.{u}) : Prop :=
  ξ < μ ∧ ∀ (I : Type u) (a : I → Cardinal.{u}), #I < θ → Function.Injective a →
    (∀ i, (a i).IsRegular) → (∀ i, ξ < a i) → (∃ L < μ, ∀ i, a i ≤ L) →
    ∀ τ, CompletePossible a σ τ → τ < μ

theorem GammaClosedBeyond.inaccessible (h : GammaClosedBeyond μ θ σ ξ)
    (hrθ : θ.IsRegular) (hl : θ ≤ ξ) : GammaInaccessibleBeyond μ θ σ ξ := by
  refine ⟨h.1,?_⟩
  rintro I a hi hin hr hmin ⟨L,hL,hmax⟩ τ ⟨ht,J,hj,hc,htcf⟩
  by_contra! hn
  obtain ⟨s⟩ := strict_scale_of_tcf hr htcf ht
  obtain ⟨ν,hlν,huν,hg⟩ := extract_gamma hr hin hmin hmax hj hc
    (S := univ) mk_univ.le (J.eventually_of_forall fun _ => trivial) (hL.trans_le hn) ht s
  have hθν := hl.trans_lt hlν
  obtain ⟨hlo,hhi⟩ := hg.cof_bounds
  have hν : ν.IsSingular := ⟨hrθ.aleph0_le.trans hθν.le,(hhi.trans_lt (hi.trans hθν)).ne⟩
  exact (h.2 ν hlν (huν.trans_lt hL) hν hlo (hhi.trans_lt hi)).not_ge
    (hn.trans (hg.representable hν hi (hi.trans hθν)).le_pp)

/-- It is enough to forbid representations of the single target μ⁺.
We retain the entire critical interval, even when the supremum equals μ. -/
theorem GammaInaccessibleBeyond.excludes_succ (h : GammaInaccessibleBeyond μ θ σ ξ)
    (hl : ξ < η) (hu : η < μ) : ¬GammaRepresentable η θ σ (Order.succ μ) := by
  rintro ⟨_,_,ht,I,a,J,hi,hin,hr,_,hb,hj,hc,he,htcf,_⟩
  let S := {i | ξ < a i}
  obtain ⟨hk,h'⟩ := restrict_tcf hr hj ht htcf (S := S) (he ξ hl)
  exact (Order.lt_succ μ).not_ge (h.2 S (fun i => a i.val)
    ((mk_subtype_le _).trans_lt hi) (hin.comp Subtype.val_injective) (fun _ => hr _)
    (fun i => i.property) ⟨η,hu,fun i => (hb i.val).le⟩ _
    ⟨ht,_,hk,complete_restrict hc S,h'⟩).le

theorem gammaClosedBeyond_iff_excludes_succ (hm : μ.IsSingular) (hr : θ.IsRegular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) (hl : θ ≤ ξ) :
    GammaClosedBeyond μ θ σ ξ ↔
      ξ < μ ∧ ∀ η, ξ < η → η < μ → ¬GammaRepresentable η θ σ (Order.succ μ) := by
  refine ⟨fun h => ⟨h.1,fun _ hη hu => (h.inaccessible hr hl).excludes_succ hη hu⟩,?_⟩
  rintro ⟨hξ,he⟩
  refine ⟨hξ,fun η hη hu hs _ _ => lt_of_not_ge fun hn => he η hη hu ?_⟩
  exact (GammaRepresentable.succ hm hlo hhi).inverse_mono hs (hl.trans hη.le) hr hu hn

theorem gammaClosedBeyond_iff_inaccessible (hm : μ.IsSingular) (hr : θ.IsRegular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) (hl : θ ≤ ξ) :
    GammaClosedBeyond μ θ σ ξ ↔ GammaInaccessibleBeyond μ θ σ ξ :=
  ⟨fun h => h.inaccessible hr hl,fun h =>
    (gammaClosedBeyond_iff_excludes_succ hm hr hlo hhi hl).mpr
      ⟨h.1,fun _ l u => h.excludes_succ l u⟩⟩

theorem eventuallyGammaClosed_iff_inaccessible (hm : μ.IsSingular) (ht : θ < μ)
    (hr : θ.IsRegular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    EventuallyGammaClosed μ θ σ ↔ ∃ ξ, GammaInaccessibleBeyond μ θ σ ξ := by
  constructor
  · rintro ⟨ξ,hξ,h⟩
    have h' : GammaClosedBeyond μ θ σ (max θ ξ) :=
      ⟨max_lt ht hξ,fun η l => h η ((le_max_right _ _).trans_lt l)⟩
    exact ⟨_,h'.inaccessible hr (le_max_left _ _)⟩
  · rintro ⟨ξ,hξ,h⟩
    have h' : GammaInaccessibleBeyond μ θ σ (max θ ξ) :=
      ⟨max_lt ht hξ,fun I a hi hin ha hl =>
        h I a hi hin ha (fun i => (le_max_right _ _).trans_lt (hl i))⟩
    exact ⟨_,(gammaClosedBeyond_iff_inaccessible hm hr hlo hhi (le_max_left _ _)).mpr h'⟩

/-- The bound also applies to indexed subfamilies with repeated labels. -/
theorem GammaInaccessibleBeyond.completeOn_lt (h : GammaInaccessibleBeyond μ θ σ ξ)
    (hl : θ ≤ ξ) (hi : #I < θ) (hr : ∀ i, (a i).IsRegular) {S : Set I}
    (hmin : ∀ i ∈ S, ξ < a i) (hmax : ∃ L < μ, ∀ i ∈ S, a i ≤ L)
    (hw : CompleteOn a S σ τ) : τ < μ := by
  obtain ⟨L,hL,hb⟩ := hmax
  have hs : #S < θ := (mk_subtype_le _).trans_lt hi
  obtain ⟨X,b,hx,hin,he,hc⟩ := ((completePossible_restrict_iff hr S).mpr hw).distinct
    (fun i => hr i.val) (fun i => hs.trans (hl.trans_lt (hmin _ i.property)))
  have eq (x : X) : ∃ i : S, a i.val = b x := by
    have hx : b x ∈ range b := mem_range_self x
    rwa [he] at hx
  refine h.2 X b (hx.trans_lt hs) hin ?_ ?_ ⟨L,hL,?_⟩ τ hc
  · intro x
    obtain ⟨i,hi⟩ := eq x
    exact hi ▸ hr i.val
  · intro x
    obtain ⟨i,hi⟩ := eq x
    exact (hmin _ i.property).trans_eq hi
  · intro x
    obtain ⟨i,hi⟩ := eq x
    exact hi.symm.trans_le (hb _ i.property)

/-- If the target reaches μ, then the *given* ideal already contains all
bounded sets of coordinates. Localizing that same ideal avoids assuming
that arbitrary ultrafilter extensions preserve completeness. -/
theorem GammaInaccessibleBeyond.tails (h : GammaInaccessibleBeyond μ θ σ ξ)
    (hl : θ ≤ ξ) (hi : #I < θ) (hr : ∀ i, (a i).IsRegular) (hmin : ∀ i, ξ < a i)
    (hc : SetIdeal.CompleteBelow J σ) (hu : μ ≤ τ) (ht : τ.IsRegular)
    (htcf : HasTrueCofinality (frame a J) (length τ)) :
    ∀ ρ < μ, J.Eventually fun i => ρ < a i := by
  intro ρ hρ
  by_contra hn
  let S := {i | ¬ρ < a i}
  have hk : (J.localize (· ∈ S)).IsProper := (J.localize_isProper_iff (· ∈ S)).mpr hn
  obtain ⟨s⟩ := strict_scale_of_tcf hr htcf ht
  apply hu.not_gt
  apply h.completeOn_lt hl hi hr (S := S) (fun i _ => hmin i)
    ⟨ρ,hρ,fun _ h => le_of_not_gt h⟩
  exact ⟨ht,_,hk,complete_localize hc S,
    J.subset_small J.empty_small (fun _ he => he.1 he.2),
    tcf_of_scale _ ht ((s.withLargerIdeal _ (J.le_localize (· ∈ S))).toScale hk)⟩

/-- A high complete cofinality on a small profile above the cutoff is
representable at μ. No explicit tail condition on the witness is needed. -/
theorem GammaInaccessibleBeyond.representable (h : GammaInaccessibleBeyond μ θ σ ξ)
    (hm : μ.IsSingular) (hl : θ ≤ ξ) (hi : #I < θ) (hr : ∀ i, (a i).IsRegular)
    (hmin : ∀ i, ξ < a i) (hmax : ∀ i, a i < μ) (hu : μ ≤ τ)
    (hw : CompletePossible a σ τ) : GammaRepresentable μ θ σ τ := by
  obtain ⟨ht,J,hj,hc,h'⟩ := hw
  exact GammaRepresentable.of_product hm (hl.trans h.1.le) hi hr hmax hj hc
    (h.tails hl hi hr hmin hc hu ht h') ht h'

end InfinitaryCombinatorics.PCF
