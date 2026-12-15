import InfinitaryCombinatorics.PCF.ImageRefinement
import InfinitaryCombinatorics.PCF.CompleteSpectrum

/-!
# Small supports as images of the trivial ideal

Eisworth, *Covering numbers and pcf theory*, Definition 1.3 and
Lemma 3.1. A size ≤ θ test uses Γ(θ⁺, σ) in the paper. We compare
three presentations on the **same** family of functions, including
strict bounds on partial products. Only the last equality uses
progressivity.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {θ σ τ : Cardinal.{u}} {D : Set (Section a)}

/-- Small support is exactly extension of an image of the least ideal. -/
theorem extendsImage_empty_iff (hj : J.IsProper) :
    ExtendsImage (Ideal.emptyOnly Y) J ↔ ∃ S : Set I, #S ≤ #Y ∧ J.Eventually (· ∈ S) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨range p,mk_range_le,hp _ (fun y h => h (mem_range_self y))⟩
  · rintro ⟨S,hS,he⟩
    have hn : S.Nonempty := by
      by_contra h
      exact hj.not_eventually_of_forall_not (fun i hi => h ⟨i,hi⟩) he
    obtain ⟨i,_⟩ := hn
    obtain ⟨e⟩ : Nonempty (S ↪ Y) := hS
    let p := Function.extend e (Subtype.val : S → I) (fun _ => i)
    refine ⟨p,fun T hT => J.subset_small he ?_⟩
    intro j hj' hjS
    apply hT (e ⟨j,hjS⟩)
    simpa only [p,e.injective.extend_apply] using hj'

/-- Actual small subproducts and proper σ-complete ideals **on them**. -/
def GammaPossible (a : I → Cardinal.{u}) (θ σ τ : Cardinal.{u}) : Prop :=
  ∃ S : Set I, #S ≤ θ ∧ CompletePossible (fun i : S => a i.val) σ τ

theorem imagePossible_empty_iff (hr : ∀ i, (a i).IsRegular) :
    ImagePossible (Ideal.emptyOnly Y) a σ τ ↔ GammaPossible a #Y σ τ := by
  constructor
  · rintro ⟨ht,J,hj,hc,he,h⟩
    obtain ⟨S,hS,hv⟩ := (extendsImage_empty_iff hj).mp he
    exact ⟨S,hS,(completePossible_restrict_iff hr S).mpr ⟨ht,J,hj,hc,hv,h⟩⟩
  · rintro ⟨S,hS,h⟩
    obtain ⟨ht,J,hj,hc,hv,h⟩ := (completePossible_restrict_iff hr S).mp h
    exact ⟨ht,J,hj,hc,(extendsImage_empty_iff hj).mpr ⟨S,hS,hv⟩,h⟩

/-- Strict domination of a function defined only on the current support.
Both the support and this function precede the choice of the rows. -/
theorem gammaCofinal_iff_partial (hr : ∀ i, (a i).IsRegular) :
    GammaCofinal a θ σ D ↔ ∀ S : Set I, #S ≤ θ →
      ∀ g : Section (fun i : S => a i.val),
        ∃ F : Set D, #F < σ ∧ ∀ i : S, ∃ d ∈ F, g i < d.val i.val := by
  classical
  constructor
  · intro h S hS g
    have ex (i : I) : ∃ x : Point (a i), ∀ hi : i ∈ S, g ⟨i,hi⟩ < x := by
      letI := Cardinal.noMaxOrder (hr i).aleph0_le
      by_cases hi : i ∈ S
      · obtain ⟨x,hx⟩ := exists_gt (g ⟨i,hi⟩)
        exact ⟨x,fun _ => hx⟩
      · haveI : Nonempty (Point (a i)) := mk_ne_zero_iff.mp (by
          simpa only [Point,mk_ord_toType] using (hr i).pos.ne')
        exact ⟨Classical.arbitrary _,fun hi' => (hi hi').elim⟩
    choose w hw using ex
    obtain ⟨F,hF,hf⟩ := h w S hS
    refine ⟨F,hF,fun i => ?_⟩
    obtain ⟨d,hd,hle⟩ := hf _ i.property
    exact ⟨d,hd,(hw _ i.property).trans_le hle⟩
  · intro h g S hS
    obtain ⟨F,hF,hf⟩ := h S hS (fun i => g i.val)
    refine ⟨F,hF,fun i hi => ?_⟩
    obtain ⟨d,hd,hlt⟩ := hf ⟨i,hi⟩
    exact ⟨d,hd,hlt.le⟩

theorem imageCofinal_empty_iff (hr : ∀ i, (a i).IsRegular) (hs : 0 < σ) :
    ImageCofinal (Ideal.emptyOnly Y) a σ D ↔ GammaCofinal a #Y σ D := by
  classical
  constructor
  · intro h g S hS
    by_cases hn : S.Nonempty
    · let K := (Ideal.emptyOnly I).localize S.Mem
      have hk : K.IsProper := (Ideal.localize_isProper_iff _ _).mpr
        fun he => he hn.choose hn.choose_spec
      have hv : K.Eventually (· ∈ S) := fun _ h => h.1 h.2
      obtain ⟨F,hF,hf⟩ := h K hk (complete_localize (complete_emptyOnly I σ) S)
        ((extendsImage_empty_iff hk).mpr ⟨S,hS,hv⟩) g
      refine ⟨F,hF,fun i hi => ?_⟩
      obtain ⟨d,hd,hlt⟩ := not_not.mp (fun he => hf i ⟨he,hi⟩)
      exact ⟨d,hd,hlt.le⟩
    · exact ⟨∅,by simpa using hs,fun i hi => (hn ⟨i,hi⟩).elim⟩
  · intro h K hk _ he g
    obtain ⟨S,hS,hv⟩ := (extendsImage_empty_iff hk).mp he
    obtain ⟨F,hF,hf⟩ := (gammaCofinal_iff_partial hr).mp h S hS (fun i => g i.val)
    exact ⟨F,hF,K.eventually_mono hv fun i hi => hf ⟨i,hi⟩⟩

noncomputable def gammaCofinality (a : I → Cardinal.{u}) (θ σ : Cardinal.{u}) :
    Cardinal.{u} :=
  sInf {M | ∃ D : Set (Section a), #D ≤ M ∧ GammaCofinal a θ σ D}

theorem imageCofinality_empty (Y : Type u) (hr : ∀ i, (a i).IsRegular) (hs : 0 < σ) :
    imageCofinality (Ideal.emptyOnly Y) a σ = gammaCofinality a #Y σ := by
  simp only [imageCofinality,gammaCofinality,imageCofinal_empty_iff hr hs]

theorem gammaCofinality_spec (θ : Cardinal.{u}) (hr : ∀ i, (a i).IsRegular) (hs : 1 < σ) :
    IsLeast {M | ∃ D : Set (Section a), #D ≤ M ∧ GammaCofinal a θ σ D}
      (gammaCofinality a θ σ) := by
  simpa only [imageCofinality_empty _ hr (zero_lt_one.trans hs),Point,mk_ord_toType,
    imageCofinal_empty_iff hr (zero_lt_one.trans hs)] using
      imageCofinality_spec (Ideal.emptyOnly (Point θ)) hr hs

/-- Lemma 3.1, at Γ(θ⁺, σ); no uncountability hypothesis on σ. -/
theorem gammaCofinality_eq (θ : Cardinal.{u}) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    gammaCofinality a θ σ = sSup {τ | GammaPossible a θ σ τ} := by
  simpa only [imageCofinality_empty _ hr hs.pos,Point,mk_ord_toType,imagePossible_empty_iff hr]
    using imageCofinality_eq (Ideal.emptyOnly (Point θ)) hr hp hs

end InfinitaryCombinatorics.PCF
