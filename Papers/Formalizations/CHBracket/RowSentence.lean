import Formalizations.CHBracket.RowContinuum

/-!
# The actual forcing predicate for the continuum sentence

Use the quotient computation for every generic through a condition
to reflect truth back to that condition in a countable ground.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean

theorem derive_countable {T : YesMetaZFC.SetTheory.Theory} {t : Sentence}
    (ex : T Axioms.extensionality) (proof : ∀ M : Structure.{1}, M.Models T →
      Enumerated M → M.SatisfiesSentence t) : Derives T t := by
  apply LargeModels.complete ex
  intro M m
  rw [at_env _ M.nonempty.some]
  obtain ⟨N,_,theory,η,agree,u⟩ := FirstOrderSemantics.countable_env_l M m.1
    (⟨Fin.elim0,fun _ => M.nonempty.some⟩ : Env M 0)
  apply (agree _ t.freeClosed).mpr
  have a := (Structure.satisfiesSentence_iff N t).mp (proof N ((theory T).mpr m) u) η.free
  exact (Formula.closed_env_l _ t.freeClosed (funext (fun i => Fin.elim0 i))).mp a

include Z in
theoremₛ witness_of_all {t : Sentence} {D V}
    (count : Enumerated S) (order : Cond_order_d S D V D) (ne : ∃ p, S.mem p D)
    (proof : ∀ U, Generic_d S D V D U → (extension_l S zf D V D U).SatisfiesSentence t) :
    Witness_d (M := S) t D V := by
  obtain ⟨f,u⟩ := count
  refine ⟨ne,order,fun p h => ?_⟩
  have nz : p ≠ D := fun e => KP.mem_irrefl_d kp D (e ▸ h)
  apply forces_countable_l order zf f u t.formula t.freeClosed
    (⟨Fin.elim0,fun _ => D⟩ : Env S 0) (fun i => Fin.elim0 i) h nz
  intro U g _ η _
  have a := (Structure.satisfiesSentence_iff _ _).mp (proof U g) η.free
  exact (Formula.closed_env_l _ t.freeClosed (funext (fun i => Fin.elim0 i))).mp a

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
variable {D V : S.Domain} {U : S.Domain → Prop}

theorem background (count : Enumerated S) (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (gen : Generic_d S D V D U) {e} (m : P.Ground D V U e) :
    ∃ Q, Background_d (pairing m.zfc) (e P.ω) (e P.X) (e κ) Q := by
  have z := ZFC.models_zf_l m.zfc
  obtain ⟨one,two,reg,cont⟩ := P.values lt h gen m count
  obtain ⟨Q,q⟩ := ZF.exists_powerSet z (e P.ω)
  exact ⟨Q,m.nat,
    ⟨one.isCardinal z _,one.not_cardinalLessOrEqual (ZF.modelsKP z),
      fun i u => (one.2 i (one.1.mem u)).mp u⟩,
    ⟨reg.1,(image_member_l e m.inj m.full).mpr (P.first_lt lt),
      fun i u => (two.2 i (two.1.mem u)).mp u⟩,q,cont Q q⟩

theorem paper_continuum (count : Enumerated S) (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (gen : Generic_d S D V D U) : (P.ext D V U).SatisfiesSentence continuumTwo := by
  obtain ⟨e,m⟩ := P.ground h gen
  obtain ⟨Q,q⟩ := P.background count lt h gen m
  rw [at_env _ (e P.ω)]
  exact (continuumTwo_sat_l (pairing m.zfc) m.zfc.1 _).mpr ⟨e P.ω,e P.X,e κ,Q,q⟩

theorem forces_continuum (count : Enumerated S) (lt : Inaccessible_d I κ) (h : P.Row κ D V) :
    Witness_d (M := S) continuumTwo D V :=
  witness_of_all P.z count (P.stable h).1.order ⟨P.b,(P.stable h).1.base⟩
    (fun _ => P.paper_continuum count lt h)

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
