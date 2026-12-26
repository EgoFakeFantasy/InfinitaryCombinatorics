import InfinitaryCombinatorics.InnerModel.Lists.WeakTransfer
import InfinitaryCombinatorics.InnerModel.SingularSquare

/-! # Weak square at singulars of the Dodd–Jensen core

Internal statements quantify over all singular cardinals of the core.
We only use them at the singular cardinals of the ambient model. The
graph produced there has an injection in the core for each of its rows.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Width
open InfinitaryCombinatorics.Jensen.Square


open YesMetaZFC.Model.Forcing.Internal
section
variable (p : M.Models KP)

set_predicate CoreWidths / coreWidths_m (w a F) in M using p, p.1 :=
  ⟪∀ b B, rd_entry0_sat_l(b,B,F) → Dj_small_d(w,a,B)⟫

end

section
variable (Z : M.Models ZF)
local_alias "p" => ZF.modelsKP Z

set_predicate CoreWeakAt / coreWeakAt_m (w a t F) in M using p, Z, Z.1 :=
  ⟪Dj_core_d(w,F) ∧ (∃ S, limits_sat(t,S) ∧ families_sat(a,t,S,F)) ∧
    CoreWidths(w,a,F)⟫

set_predicate SingularWeakLaw / singularWeakLaw_m () in M using (pairs Z), Z, Z.1 :=
  ⟪∀ a t, (Formula.satisfies_isCardinal_iff(a) ∧
    ∃ ν ∈ a, Formula.satisfies_isCofinality_iff(ν,a)) → hartogs_sat_l(t,a) →
    weak_sat(a,t)⟫

set_predicate SingularCoreWeakLaw / singularCoreWeakLaw_m () in M using (pairs Z), Z, Z.1 :=
  ⟪∀ w a t, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(a) ∧
      ∃ ν ∈ a, Formula.satisfies_isCofinality_iff(ν,a)) → hartogs_sat_l(t,a) →
    ∃ F, CoreWeakAt(w,a,t,F)⟫

end

def singularWeakSquares : Sentence := ⟨singularWeakLaw_m,singularWeakLaw_m_freeClosed⟩
def singularCoreWeakSquares : Sentence :=
  ⟨singularCoreWeakLaw_m,singularCoreWeakLaw_m_freeClosed⟩

theoremₛ singularWeakSquares_iff (Z : M.Models ZF) :
    M.SatisfiesSentence singularWeakSquares ↔ SingularWeakLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed singularWeakSquares f).symm.trans
    (singularWeakLaw_sat_l Z (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ singularCoreWeakSquares_iff (Z : M.Models ZF) :
    M.SatisfiesSentence singularCoreWeakSquares ↔ SingularCoreWeakLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed singularCoreWeakSquares f).symm.trans
    (singularCoreWeakLaw_sat_l Z (⟨Fin.elim0,f⟩ : Env M 0))

section
variable (Z : M.Models ZF) {w : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- Reading a graph with width certificates from the core requires
no correctness assumption on the height. -/
theoremₛ coreWeakAt_iff {a t : D.Domain} {F : M.Domain}
    (oa : D.IsOrdinal a) (ot : D.IsOrdinal t) :
    CoreWeakAt Z w a.val t.val F ↔ ∃ f : D.Domain, f.val = F ∧ WeakGraph W a t f := by
  have im := dj_core_inner_l Z w
  constructor
  · rintro ⟨cf,sys,bd⟩
    let f : D.Domain := ⟨F,cf⟩
    refine ⟨f,rfl,weakGraph_reflect W Z e im.inj im.full oa ot ?_ sys⟩
    intro b B edge _
    exact dj_small_core_l Z hw (a := B) (d := a)
      (bd _ _ ((transportEntry l k e im.inj im.full b B f).mp edge))
  · rintro ⟨f,rfl,sys⟩
    refine ⟨f.property,weakGraph_image W Z e im.inj im.full oa ot sys,?_⟩
    intro b B edge
    obtain_dep ⟨x,Y,xy,rfl,rfl⟩ := image_entry_pull_l l Z.1 e im.inj im.full (F := f) edge
    obtain_dep ⟨_,_,_,_,_,_,_,rows⟩ := sys
    exact dj_core_small_l Z hw (a := Y) (d := a) (rows x Y xy).2.1

end

section
variable (C : M.Models ZFC) {w a t : M.Domain} (hw : M.IsOmega w)
local_alias "Z" => ZFC.models_zf_l C
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw
variable (no : ¬ Im_measurable_d Z)
include hw no

theoremₛ core_weak_of_internal (sing : M.IsSingularCardinal (pairs Z) a)
    (ht : M.IsHartogsNumber (pairs Z) t a)
    (internal : M.SatisfiesSentence (inK singularWeakSquares)) :
    ∃ F, CoreWeakAt Z w a t F := by
  let b : D.Domain := ⟨a,dj_core_ordinal_l Z _ sing.1.1⟩
  let u : D.Domain := ⟨t,dj_core_ordinal_l Z _ ht.1⟩
  have singular := dj_core_singular_l C hw no (a := b) sing
  have next := dj_singular_successor_l C hw no (a := b) (t := u) sing ht
  have law := (singularWeakSquares_iff W).mp ((inK_iff Z hw singularWeakSquares).mp internal)
  obtain_dep ⟨S,lim,f,sys⟩ := law b u singular next
  exact ⟨f.val,(coreWeakAt_iff Z hw singular.1.1 next.1).mpr ⟨f,rfl,S,lim,sys⟩⟩

end

theoremₛ singularCoreWeakSquares_derives :
    Derives noMeasurableTheory (implication (inK singularWeakSquares) singularCoreWeakSquares) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,no⟩ := models_iff.mp h
  rw [implication_iff,singularCoreWeakSquares_iff (ZFC.models_zf_l C)]
  exact fun p _ _ _ hw s t => core_weak_of_internal C hw no s t p

theoremₛ singularWeakSquares_transfer_derives :
    Derives noMeasurableTheory (implication (inK singularWeakSquares) singularWeakSquares) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,no⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  obtainₛ w,hw := ⟪ωₛ[N]⟫ via Z
  rw [implication_iff,singularWeakSquares_iff Z]
  intro internal a t sing ht
  obtain_dep ⟨F,_,⟨S,lim,fam⟩,_⟩ := core_weak_of_internal C hw no sing ht internal
  exact ⟨S,lim,F,fam⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
