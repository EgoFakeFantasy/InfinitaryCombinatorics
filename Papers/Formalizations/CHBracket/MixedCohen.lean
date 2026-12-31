import Formalizations.CHBracket.CohenFactors
import Formalizations.CHBracket.MixedModels
import Formalizations.CHBracket.RowSentence
import Formalizations.CHBracket.CohenPositive

/-!
# A single extension over the original strongly Ramsey ground

Append the Cohen order to the mixed iteration. Every generic for
the resulting order projects to a mixed generic. Factoring produces
a positive extension over that intermediate model.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

namespace Mixed

variable (A : Mixed M)

structure Appended (C D : M.Domain) where
  J : M.Domain
  square : M.IsCartesianProduct (pairing A.P.z) J A.length A.length
  step : Cohen.Step A.P.z A.D A.V A.P.b J C D

theorem append : ∃ C D, Nonempty (A.Appended C D) := by
  obtain ⟨J,j⟩ := KP.kprod_exists_l (ZF.modelsKP (ZFC.models_zf_l A.P.z)) A.length A.length
  have t := (A.P.stable A.last).1
  obtain ⟨C,D,⟨r⟩⟩ := Cohen.step A.P.z t.order t.base J
  exact ⟨C,D,⟨⟨J,j,r⟩⟩⟩

variable {A} {C D : M.Domain} (r : A.Appended C D)

abbrev combined (V : M.Domain → Prop) := extension_l M (ZFC.models_zf_l A.P.z) C D C V

include r in
theorem Appended.factor {V : M.Domain → Prop} (gen : Generic_d M C D C V) :
    let U := First_generic_d M A.D A.V V
    let N := A.P.ext A.D A.V U
    Generic_d M A.D A.V A.D U ∧
    ∃ (z : N.Models ZFC) (e : M.Domain → N.Domain),
      (∀ a s, Check_d M A.P.b a s → Qval_d M A.D A.V A.D U s (e a)) ∧
      ∃ Q L H, Generic_d N Q L Q H ∧ Cond_order_d N Q L Q ∧
        (extension_l N (ZFC.models_zf_l z) Q L Q H).Models positive ∧
        Miso_over_d (combined (A := A) (C := C) (D := D) V)
          (extension_l N (ZFC.models_zf_l z) Q L Q H) (Gval_d M C D C V)
          (fun x => Gval_d N Q L Q H (e x)) := by
  obtain ⟨g,_,z,e,check,full,inj,Q,L,H,spec,h,iso⟩ := r.step.factor gen
  obtain ⟨j,m⟩ := A.P.ground A.last g
  have eq : j = e := by
    funext x
    obtain ⟨s,y,_⟩ := zf_check_l M (ZFC.models_zf_l A.P.z) (A.P.stable A.last).1.base x
    exact qval_unique_l (m.checks x s y) (check x s y)
  subst j
  obtain ⟨P,a⟩ := A.P.background A.count A.ready.2.1 A.last g m
  have square := image_product_l (hEN := z.1)
    (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z))) e inj full r.square
  obtain ⟨_,_,order,_⟩ := cohen_spec_forcing_l _ z spec
  exact ⟨g,z,e,check,Q,L,H,h,order,Cohen.all_positive z a square spec h,iso⟩

include r in
theorem Appended.positive_model {V : M.Domain → Prop} (gen : Generic_d M C D C V) :
    (combined (A := A) (C := C) (D := D) V).Models positive := by
  obtain ⟨_,_,_,_,_,_,_,_,_,y,iso⟩ := r.factor gen
  exact positive_iff.mpr ⟨preserves_zfc_l r.step.result A.P.z gen,
    (Cohen.transport iso _).mpr (positive_iff.mp y).2⟩

include r in
theorem Appended.witness (t : Sentence) (h : positive t) : Witness_d (M := M) t C D :=
  witness_of_all A.P.z A.count r.step.result r.step.ne
    fun _ gen => (r.positive_model gen).2 t h

include r in
theorem Appended.goal : Witness_d (M := M) yesGoal C D :=
  witness_of_all A.P.z A.count r.step.result r.step.ne
    fun _ gen => (positive_iff.mp (r.positive_model gen)).2

end Mixed

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
