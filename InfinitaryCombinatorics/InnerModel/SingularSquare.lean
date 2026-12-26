import InfinitaryCombinatorics.InnerModel.CoreRelativization
import InfinitaryCombinatorics.InnerModel.PowerAgreement
import InfinitaryCombinatorics.InnerModel.SquareReflection

/-! # Square at singular cardinals, from K to the ambient model

The hypothesis about K is the actual syntactic relativization of the
singular-square sentence. Its implication to ambient square uses only
singularity and successor correctness. An independent proof of square
in K is not an input to the power-agreement case.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.System
open InfinitaryCombinatorics.Jensen.Thinning InfinitaryCombinatorics.Jensen.Width
open YesMetaZFC.SetTheory.Ideal

section
variable (Z : M.Models ZF)

set_predicate SingularSquaresLaw / singularSquaresLaw_m () in M using (pairs Z), Z, Z.1 :=
  ⟪∀ a t, (Formula.satisfies_isCardinal_iff(a) ∧
      ∃ ν ∈ a, Formula.satisfies_isCofinality_iff(ν,a)) → hartogs_sat_l(t,a) →
    square_sat(a,t)⟫

end

section
variable (p : M.Models KP)

set_predicate CoreSquareAt / coreSquareAt_m (w a t F) in M using p, p.1 :=
  ⟪Dj_core_d(w,F) ∧ ∃ S, limits_sat(t,S) ∧ system_sat(a,t,S,F)⟫

set_predicate LocalSquareLaw / localSquareLaw_m () in M using p, (kp_pair_l p), p.1 :=
  ⟪∀ w a t, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(a) ∧
      ∃ ν ∈ a, Formula.satisfies_isCofinality_iff(ν,a)) → hartogs_sat_l(t,a) →
    CorePowerAgreement(w,a) →
      InnerNext_d(a,t) ∧ ∃ F, l_sat_l(F) ∧ CoreSquareAt(w,a,t,F) ∧
        ∀ D, ¬ Oc_square_thread_d(t,F,D)⟫

end

def singularSquares : Sentence := ⟨singularSquaresLaw_m, singularSquaresLaw_m_freeClosed⟩
def localSquare : Sentence := ⟨localSquareLaw_m, localSquareLaw_m_freeClosed⟩

theoremₛ singularSquares_iff (Z : M.Models ZF) :
    M.SatisfiesSentence singularSquares ↔ SingularSquaresLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed singularSquares f).symm.trans
    (singularSquaresLaw_sat_l Z (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ localSquare_iff (Z : M.Models ZF) :
    M.SatisfiesSentence localSquare ↔ LocalSquareLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed localSquare f).symm.trans
    (localSquareLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (Z : M.Models ZF) {w : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw
include hw

/-- Membership of the graph in K, together with the ambient check, is
equivalent to the square-graph assertion made by K itself. -/
theoremₛ coreSquareAt_iff {a t : D.Domain} {F : M.Domain}
    (oa : D.IsOrdinal a) (ot : D.IsOrdinal t) :
    CoreSquareAt k w a.val t.val F ↔ ∃ f : D.Domain, f.val = F ∧ SquareGraph a t f := by
  have im := dj_core_inner_l Z w
  constructor
  · rintro ⟨cf, sq⟩
    exact ⟨⟨F, cf⟩, rfl, (squareGraph_iff W Z Subtype.val im.inj im.full oa ot).mpr sq⟩
  · rintro ⟨f, rfl, sq⟩
    exact ⟨f.property, (squareGraph_iff W Z Subtype.val im.inj im.full oa ot).mp sq⟩

end

section
variable (C : M.Models ZFC) {w : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z w
variable (hw : M.IsOmega w)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨w, dj_core_ordinal_l Z w (hw.isOrdinal k)⟩ : D.Domain)
include hw

variable (no : ¬ Im_measurable_d Z)
include no

theoremₛ core_graph_of_internal {a t : M.Domain} (sing : M.IsSingularCardinal I a)
    (ht : M.IsHartogsNumber I t a) (internal : M.SatisfiesSentence (inK singularSquares)) :
    ∃ F, CoreSquareAt k w a t F ∧ ∀ B, ¬ Oc_square_thread_d I t F B := by
  let b : D.Domain := ⟨a, dj_core_ordinal_l Z _ sing.1.1⟩
  let u : D.Domain := ⟨t, dj_core_ordinal_l Z _ ht.1⟩
  have singular := dj_core_singular_l C hw no (a := b) sing
  have next := dj_singular_successor_l C hw no (a := b) (t := u) sing ht
  have inside := (singularSquares_iff W).mp ((inK_iff Z hw singularSquares).mp internal)
  obtain_dep ⟨S, lim, f, short⟩ := inside b u singular next
  have out := (coreSquareAt_iff Z hw (F := f.val) singular.1.1 next.1).mpr
    ⟨f, rfl, S, lim, short⟩
  have wa := dj_singular_uncountable_l Z hw sing
  have inf : M.IsInfiniteCardinal I w a :=
    ⟨sing.1, ZF.exists_inclusionInjection Z I (sing.1.1.transitive w wa)⟩
  obtain_dep ⟨T, tm, system⟩ := out.2
  exact ⟨f.val, out, no_thread C hw inf (hartogs_successor Z sing.1 ht) tm system⟩

theoremₛ localSquare_of_agreement {a t : M.Domain} (sing : M.IsSingularCardinal I a)
    (ht : M.IsHartogsNumber I t a) (agree : CorePowerAgreement k w a) :
    InnerNext_d k a t ∧ ∃ F, L_d F ∧ CoreSquareAt k w a t F ∧
      ∀ B, ¬ Oc_square_thread_d I t F B := by
  obtain_dep ⟨H, _, _, charts⟩ := localCharts_of_singular C hw no sing ht
  have wa := dj_singular_uncountable_l Z hw sing
  have inf : M.IsInfiniteCardinal I w a :=
    ⟨sing.1, ZF.exists_inclusionInjection Z I (sing.1.1.transitive w wa)⟩
  obtain_dep ⟨next, S, lim, f, lf, sys⟩ :=
    (regionAgreement C hw wa sing.1 charts.1).2.2 agree
  exact ⟨next, f, lf, ⟨dj_core_of_single_l Z (.inl lf), S, lim, sys⟩,
    no_thread C hw inf (hartogs_successor Z sing.1 ht) lim sys⟩

end

theoremₛ singularSquares_transfer_derives :
    Derives noMeasurableTheory (implication (inK singularSquares) singularSquares) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  obtainₛ w, hw := ⟪ωₛ[N]⟫ via Z
  rw [implication_iff, singularSquares_iff Z]
  intro internal a t sing ht
  obtain_dep ⟨F, ⟨_, S, lim, sq⟩, _⟩ := core_graph_of_internal C hw no sing ht internal
  exact ⟨S, lim, F, sq⟩

theoremₛ localSquare_derives : Derives noMeasurableTheory localSquare := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  apply (localSquare_iff (ZFC.models_zf_l C)).mpr
  exact fun _ _ _ hw => localSquare_of_agreement C hw no

theoremₛ localSquare_failure_derives :
    Derives ZFC (implication (negated localSquare) innerMeasurable) :=
  lowerBound localSquare_derives

end InfinitaryCombinatorics.DoddJensen
