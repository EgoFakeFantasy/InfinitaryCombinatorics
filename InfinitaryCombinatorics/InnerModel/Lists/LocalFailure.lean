import InfinitaryCombinatorics.InnerModel.Lists.CoreWeak
import InfinitaryCombinatorics.InnerModel.Guessing.LocalSentence
import InfinitaryCombinatorics.InnerModel.SquareObstruction

/-! # The core-model consequences of local guessing failure

The exceptional predecessor ω₁ is not included. No assumption about
square inside K is required for the obstruction. The last implication
makes the role of weak square inside K explicit for the positive result.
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

section
variable (Z : M.Models ZF)
local_alias "I" => pairs Z
local_alias "k" => ZF.modelsKP Z

set_predicate LocalFailureLaw / localFailureLaw_m () in M using I, k, Z, Z.1 :=
  ⟪∀ w a t n, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(n,w) → n ∈ a →
    Formula.satisfies_isCardinal_iff(a) → hartogs_sat_l(t,a) → ¬ LocalPr(w,t,n) →
    (∃ d ∈ a, Formula.satisfies_isCofinality_iff(d,a)) ∧ ¬ ListLaw(a,t,n) ∧
      ¬ weak_sat(a,t) ∧ CoreSizeAgreement(w,a) ∧ DropWitness(w,a,t)⟫

set_predicate SuccessorLocalLaw / successorLocalLaw_m () in M using I, Z.1 :=
  ⟪∀ w a t n, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(n,w) → n ∈ a →
    Formula.satisfies_isCardinal_iff(a) → hartogs_sat_l(t,a) → LocalPr(w,t,n)⟫

end

def localFailure : Sentence := ⟨localFailureLaw_m,localFailureLaw_m_freeClosed⟩
def successorLocal : Sentence := ⟨successorLocalLaw_m,successorLocalLaw_m_freeClosed⟩

theoremₛ localFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence localFailure ↔ LocalFailureLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed localFailure f).symm.trans
    (localFailureLaw_sat_l Z (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ successorLocal_iff (Z : M.Models ZF) :
    M.SatisfiesSentence successorLocal ↔ SuccessorLocalLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed successorLocal f).symm.trans
    (successorLocalLaw_sat_l Z (⟨Fin.elim0,f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs Z
local_alias "k" => ZF.modelsKP Z
variable {w a : M.Domain}

theoremₛ singular_of_irregular (hw : M.IsOmega w) (wa : M.mem w a)
    (ca : M.IsCardinal I a) (irr : ¬ M.IsRegularCardinal I a) : M.IsSingularCardinal I a := by
  have inf : M.IsInfiniteCardinal I w a :=
    ⟨ca,ZF.exists_inclusionInjection Z I (ca.1.transitive _ wa)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  obtain_dep ⟨d,cf⟩ := ZF.cofinality_exists_l I Z lim
  obtain_dep ⟨g,seq⟩ := cf.hasCofinalSequence
  rcases cf.isCardinal.eq_or_mem_of_cardinalLessOrEqual Z I ca
      ⟨g,seq.isSetInjectionFromTo Z I⟩ with eq | da
  · exact (irr (eq ▸ cf)).elim
  exact ⟨ca,d,da,cf⟩

theoremₛ local_failure (no : ¬ Im_measurable_d Z) (law : LocalLaw I) :
    LocalFailureLaw Z := by
  intro w a t n hw one na ca next fail
  have wa := ca.1.transitive n na w (omega_one_gt C hw one)
  have block (h : ListOrRegular I a t n) := fail (law w a t n hw wa ca next one h)
  have sing := singular_of_irregular C hw wa ca (fun hr => block (.inr ⟨hr,na⟩))
  have lists : ¬ ListLaw I a t n := fun h => block (.inl h)
  have weak : ¬ WeakAt Z a t := fun h => lists (lists_of_weak Z ca.1 next.1 h n)
  have sq : ¬ Holds a t := fun h => weak (WeakAt.of_square Z ⟨w,wa⟩ h)
  exact ⟨sing.2,lists,weak,sizes_of_singular C hw no sing,drop_of_failure C hw no sing next sq⟩

end

theoremₛ localFailure_derives : Derives noMeasurableTheory localFailure := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,no⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  exact (localFailure_iff Z).mpr (local_failure C no
    ((local_iff Z).mp (FirstOrderSemantics.sound_l h local_derives)))

theoremₛ localFailure_lower_bound :
    Derives ZFC (implication (negated localFailure) innerMeasurable) :=
  lowerBound localFailure_derives

theoremₛ successorLocal_derives :
    Derives noMeasurableTheory (implication (inK singularWeakSquares) successorLocal) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  have law := (localFailure_iff Z).mp (FirstOrderSemantics.sound_l h localFailure_derives)
  rw [implication_iff,successorLocal_iff Z]
  intro internal w a t n hw one na ca next
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨s,_,weak,_⟩ := law w a t n hw one na ca next fail
  have all := (implication_iff _ _).mp
    (FirstOrderSemantics.sound_l h singularWeakSquares_transfer_derives) internal
  exact weak ((singularWeakSquares_iff Z).mp all a t ⟨ca,s⟩ next)

end InfinitaryCombinatorics.DoddJensen.Guessing
