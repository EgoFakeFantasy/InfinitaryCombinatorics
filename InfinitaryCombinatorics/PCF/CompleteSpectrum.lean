import InfinitaryCombinatorics.PCF.GammaContinuity

/-!
# Spectra for complete ideals

A support version of pcf with σ-complete ideals, along with composition,
the generator test and the compactness argument over complete ideals.
See Eisworth, *The Pseudopower Dichotomy*, §1.4 and §2.1. The compactness
argument below is on a fixed progressive family; no elementary submodel
or transitivity outside the given family is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {S T B : Set I} {σ τ ν : Cardinal.{u}}

/-- Membership in pcf computed with σ-complete ideals. -/
def CompletePossible (a : I → Cardinal.{u}) (σ τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ ∃ J : Ideal I, J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
    HasTrueCofinality (frame a J) (length τ)

/-- Membership witnessed by an ideal concentrating on S. -/
def CompleteOn (a : I → Cardinal.{u}) (S : Set I) (σ τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ ∃ J : Ideal I, J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
    J.Eventually (· ∈ S) ∧ HasTrueCofinality (frame a J) (length τ)

theorem CompletePossible.possible (h : CompletePossible a σ τ) (hr : ∀ i, (a i).IsRegular) :
    Possible a τ := by
  obtain ⟨ht,J,hj,_,hc⟩ := h
  exact possible_of_tcf hr hj ht hc

theorem completePossible_aleph0_iff (hr : ∀ i, (a i).IsRegular) :
    CompletePossible a ℵ₀ τ ↔ Possible a τ := by
  refine ⟨fun h => h.possible hr,?_⟩
  rintro ⟨ht,J,hj,hc⟩
  exact ⟨ht,J,hj.isProper,complete_aleph0 J,hc⟩

theorem CompleteOn.completePossible (h : CompleteOn a S σ τ) : CompletePossible a σ τ := by
  obtain ⟨ht,J,hj,hc,_,h⟩ := h
  exact ⟨ht,J,hj,hc,h⟩

theorem CompleteOn.mono (h : CompleteOn a S σ τ) (hst : S ⊆ T) : CompleteOn a T σ τ := by
  obtain ⟨ht,J,hj,hc,he,h⟩ := h
  exact ⟨ht,J,hj,hc,J.eventually_mono he (fun _ hi => hst hi),h⟩

theorem CompleteOn.coordinate (hr : ∀ i, (a i).IsRegular) {i : I} (hi : i ∈ S) :
    CompleteOn a S σ (a i) := by
  refine ⟨hr i,_,Ideal.excludePoint_isProper i,?_,not_not.mpr hi,principal_tcf _ hr i⟩
  intro X _ f h hn
  obtain ⟨x,hx⟩ := mem_iUnion.mp (show i ∈ ⋃ x, f x from hn)
  exact h x hx

/-- Restricting the product to S agrees with using proper ideals
on the original domain concentrating on S. -/
theorem completePossible_restrict_iff (hr : ∀ i, (a i).IsRegular) (S : Set I) :
    CompletePossible (fun i : S => a i.val) σ τ ↔ CompleteOn a S σ τ := by
  constructor
  · rintro ⟨ht,J,hj,hc,h⟩
    let p : S → I := Subtype.val
    have hf (i : I) : #{j // p j = i} < a i := by
      haveI : Subsingleton {j // p j = i} := ⟨fun x y =>
        Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
      exact (mk_lt_aleph0_iff.mpr inferInstance).trans_le (hr i).aleph0_le
    exact ⟨ht,_,hj.pushforward p,complete_pushforward hc p,
      J.eventually_of_forall (fun i => i.property),
      tcf_pushforward_of_small_fibres p (fun _ => rfl) hr hf hj ht h⟩
  · rintro ⟨ht,J,hj,hc,he,h⟩
    obtain ⟨hk,hh⟩ := restrict_tcf hr hj ht h he
    exact ⟨ht,_,hk,complete_restrict hc S,hh⟩

theorem completeOn_aleph0_iff (hr : ∀ i, (a i).IsRegular) :
    CompleteOn a S ℵ₀ τ ↔ OnSupport a S τ := by
  rw [← completePossible_restrict_iff hr,← possible_restrict_iff hr]
  exact completePossible_aleph0_iff fun _ => hr _

/-- Direct composition: take the sum ideal, then identify coordinates with
the same original index. In particular the witness remains σ-complete. -/
theorem CompleteOn.compose (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (hb : ∀ x, CompleteOn a S σ (b x)) (h : CompletePossible b σ τ) :
    CompleteOn a S σ τ := by
  choose D hd hc he ht using fun x => (hb x).2
  obtain ⟨ht',J,hj,hc',h⟩ := h
  let p : (Σ _ : X, I) → I := Sigma.snd
  have hf (i : I) : #{j // p j = i} < a i := by
    have hin : Function.Injective (fun j : {j // p j = i} => j.val.fst) := by
      rintro ⟨⟨x,j⟩,hj⟩ ⟨⟨y,k⟩,hk⟩ hxy
      obtain rfl : x = y := hxy
      obtain rfl : j = k := hj.trans hk.symm
      rfl
    exact (mk_le_of_injective hin).trans_lt (hp i)
  have hk := sumIdeal_proper hj hd
  refine ⟨ht',_,hk.pushforward p,complete_pushforward (sumIdeal_complete hc' hc) p,
    J.eventually_of_forall he,?_⟩
  exact tcf_pushforward_of_small_fibres p (fun _ => rfl) hr hf hk ht'
    (tcf_sumIdeal (b := fun _ => a) hj hd (fun x => (hb x).1) (fun _ => hr) ht' ht h)

theorem CompletePossible.compose (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (hb : ∀ x, CompletePossible a σ (b x)) (h : CompletePossible b σ τ) :
    CompletePossible a σ τ := by
  have hw (x) : CompleteOn a univ σ (b x) := by
    obtain ⟨ht,J,hj,hc,h⟩ := hb x
    exact ⟨ht,J,hj,hc,J.eventually_of_forall (fun _ => trivial),h⟩
  exact (CompleteOn.compose hr hp hw h).completePossible

/-- On a progressive family, the σ-completion of the threshold ideal
tests each possible cofinality on the intersection with its generator. -/
theorem Generates.completeOn_iff (h : Generates a τ B) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    CompleteOn a S σ τ ↔ ¬ (completion (belowIdeal a τ) hs).Small (· ∈ (S ∩ B : Set I)) := by
  rw [below_completion_iff hr hp hs]
  constructor
  · rintro ⟨ht,J,hj,hc,he,htcf⟩
    exact ⟨J,τ,hj,hc,J.eventually_and he (h.eventually_of_tcf hr hp ht htcf),
      le_rfl,ht,strict_scale_of_tcf hr htcf ht⟩
  · rintro ⟨J,ν,hj,hc,he,hle,hν,⟨s⟩⟩
    have ht := tcf_of_scale a hν (s.toScale hj)
    obtain ⟨hk,hk'⟩ := restrict_tcf hr hj hν ht (S := B) (J.eventually_mono he fun _ hi => hi.2)
    have hντ := h.possible_le hr (possible_of_tcf (fun _ => hr _) hk hν hk')
    obtain rfl := le_antisymm hle hντ
    exact ⟨hν,J,hj,hc,J.eventually_mono he (fun _ hi => hi.1),ht⟩

/-- Cover a support using fewer than σ generators with indices witnessed
by σ-complete ideals on that very support. It suffices to index the
generators for this smaller spectrum, not the whole ordinary spectrum. -/
theorem complete_cover (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) {B : X → Set I}
    (hb : ∀ x, Generates a (b x) (B x)) (S : Set I)
    (hk : ∀ τ, CompleteOn a S σ τ → τ ∈ range b) :
    ∃ C : Set X, #C < σ ∧ (∀ x ∈ C, CompleteOn a S σ (b x)) ∧
      S ⊆ ⋃ x ∈ C, B x := by
  classical
  let Y := {x | CompleteOn a S σ (b x)}
  let p (y : Y) (i : I) := i ∈ B y.val
  let J := coveredIdeal hs p
  have hS : J.Small (· ∈ S) := by
    by_contra hn
    obtain ⟨T,τ,ht,hpos,hτ,_,⟨s⟩⟩ := local_pcf hr hp hn
    let K := J.localize (· ∈ T)
    have hK : K.IsProper := (J.localize_isProper_iff (· ∈ T)).mpr hpos
    have htcf := tcf_of_scale _ hτ (s.toScale hK)
    have he : K.Eventually (· ∈ S) := J.subset_small J.empty_small (fun _ h => h.1 (ht h.2))
    have hw : CompleteOn a S σ τ :=
      ⟨hτ,K,hK,complete_localize (covered_complete _ _) _,he,htcf⟩
    obtain ⟨x,rfl⟩ := hk τ hw
    have hgen := (hb x).eventually_of_tcf hr hp hτ htcf
    have hsmall : K.Small (· ∈ (B x)) := J.le_localize _ _ (covered_single hs p ⟨x,hw⟩)
    exact hK (K.subset_small (K.union_small hsmall hgen) fun i _ => Classical.em (i ∈ B x))
  obtain ⟨C,hc,he⟩ := hS
  refine ⟨Subtype.val '' C,mk_image_le.trans_lt hc,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro i hi
    obtain ⟨y,hy,h⟩ := he i hi
    exact mem_iUnion₂.mpr ⟨y.val,mem_image_of_mem _ hy,h⟩

/-- A generator cover bounds every complete cofinality, not just the
particular labels used to obtain the cover. -/
theorem CompleteOn.le_of_cover (h : CompleteOn a S σ τ)
    (hr : ∀ i, (a i).IsRegular) {B : X → Set I}
    (hb : ∀ x, Generates a (b x) (B x)) {C : Set X} (hc : #C < σ)
    (hS : S ⊆ ⋃ x ∈ C, B x) : ∃ x ∈ C, τ ≤ b x := by
  obtain ⟨ht,J,hj,hc',he,h⟩ := h
  have pos : ∃ x ∈ C, ¬ J.Small (· ∈ (B x)) := by
    by_contra! hn
    have hlt := hc' hc (fun x : C => B x.val) (fun x => hn _ x.property)
    apply hj
    apply J.subset_small (J.union_small hlt he)
    intro i _
    refine or_iff_not_imp_right.mpr fun hi => ?_
    obtain ⟨x,hx,hi'⟩ := mem_iUnion₂.mp (hS (not_not.mp hi))
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hi'⟩
  obtain ⟨x,hx,hn⟩ := pos
  obtain ⟨U,hu,hl,hU⟩ := (SetIdeal.positive_iff_ultra J (B x)).mp hn
  have hu' : ¬ U.Small (· ∈ (B x)) := fun h => hu.not_small_and_compl_small _ ⟨h,hU⟩
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  have h' := tcf_of_scale _ ht ((s.withLargerIdeal _ hl).toScale hu.isProper)
  exact ⟨x,hx,Order.lt_succ_iff.mp ((cofBelow_iff a h' _).mp ((hb x).small U hu hu'))⟩

/-- The complete spectrum on S has a cofinal subset of size < σ.
Unlike ordinary pcf, this does not assert the existence of a maximum. -/
theorem completeOn_cofinal (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (S : Set I) :
    ∃ (Y : Type u) (b : Y → Cardinal.{u}), #Y < σ ∧
      (∀ y, CompleteOn a S σ (b y)) ∧
      ∀ τ, CompleteOn a S σ τ → ∃ y, τ ≤ b y := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨I,fun _ => 0,(mk_lt_aleph0_iff.mpr inferInstance).trans_le hs.aleph0_le,
      fun i => isEmptyElim i,?_⟩
    rintro _ ⟨_,J,hj,_⟩
    exact (hj (J.subset_small J.empty_small fun i _ => isEmptyElim i)).elim
  | inr h =>
    obtain ⟨b,B,hk,hB⟩ := progressive_enumeration hr hp
    obtain ⟨C,hc,hg,he⟩ := complete_cover hr hp hs (fun x => (hB x).1) S
      (fun τ h => (hk τ).mp (h.completePossible.possible hr))
    refine ⟨C,fun x => b x.val,hc,fun x => hg x.val x.property,?_⟩
    intro τ h
    obtain ⟨x,hx,h'⟩ := h.le_of_cover hr (fun x => (hB x).1) hc he
    exact ⟨⟨x,hx⟩,h'⟩

/-- A pointwise strict bound can be made uniform when cf ν ≥ σ. -/
theorem completeOn_bounded (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (hν : σ ≤ ν.ord.cof) (h : ∀ τ, CompleteOn a S σ τ → τ < ν) :
    ∃ ρ < ν, ∀ τ, CompleteOn a S σ τ → τ ≤ ρ := by
  obtain ⟨Y,b,hy,hb,he⟩ := completeOn_cofinal hr hp hs S
  have hl : ∀ y, b y < ν := fun y => h _ (hb y)
  refine ⟨⨆ y, b y,iSup_lt_of_lt_cof_ord (hy.trans_le hν) hl,?_⟩
  intro τ ht
  obtain ⟨y,hle⟩ := he τ ht
  exact hle.trans (le_ciSup (f := b) ⟨ν,forall_mem_range.mpr fun t => (hl t).le⟩ y)

end InfinitaryCombinatorics.PCF
