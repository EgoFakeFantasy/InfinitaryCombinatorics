import Formalizations.MeetingMADNegativeGlobal.NativeIndexedStep
import SuccessorOver
import NamedStep
import CountableSupport
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace IndexedFactor
open Narrow

variable {n : Nat} {ψ : BinarySchema (n+7)} {ρ : Env M n}
variable {ω δ F K b α D V X : M.Domain} {U : M.Domain → Prop}

def LocallyLaver (ψ : BinarySchema (n+7)) (ρ : Env M n) : Prop :=
  ∀ β F K B R b (sys : Row_system_d pairs β F K b) α
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    A T t,
    names ψ ρ β F K B R b A T t →
    ∀ (G : M.Domain → Prop) (gen : Generic_d M B R B G),
      let N := extension_l M zf B R B G
      ∀ Q J u : N.Domain, Qval_d M B R B G A Q →
        Qval_d M B R B G T J → Qval_d M B R B G t u →
        LocalCapture N (preserves_zfc_l (sys.stages α B R hb hr).order Z gen) Q J u

/-- Actual history-indexed Laver-property preservation. -/
theorem iteration_capture
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (factor : Proper Z ψ ρ)
    (laver : LocallyLaver Z ψ ρ)
    (family : Tests_d pairs ω X)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ δ F K)
    (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    (gen : Generic_d M D V D U) : Miller.CheckedAt Z Property ω X b D V U := by
  obtain ⟨rule,pr⟩ := rules Z hw factor
  apply Narrow.iteration Z enum onto hw family rule pr it _ hd hv gen
  intro i j B R D V succ hb hr hd hv G gen before
  obtain_dep ⟨F',K',sys,hb',hr',A,T,t,step,raw,na,nt,nu,pre,top⟩ :=
    decode_row Z hw (ordered Z factor) it succ hb hr hd hv
  exact actual_successor_capture Z hw family it.1 step nt nu pre top succ hb hr hd hv gen
    (fun g => laver i F' K' B R b sys j succ hb' hr' A T t raw _ g) before

/-- This constructs all rows and links of the history-dependent
iteration, in the original (possibly externally ill-founded) model. -/
theorem iterate {κ cf : M.Domain} (hw : M.IsOmega ω)
    (hc : M.IsCofinality pairs cf κ) (large : M.mem ω cf)
    (factor : Proper Z ψ ρ) :
    ∃ δ b F K D V, M.SuccessorOf δ κ ∧
      Row_iteration_d pairs true ω b (successor ψ) ρ δ F K ∧
      Entry_d M κ D F ∧ Entry_d M κ V K ∧
      (∀ α B R, Entry_d M α B F → Entry_d M α R K → Proper_d pairs ω B R B) ∧
      ∀ U, Generic_d M D V D U → Reads Z ω κ F K b D V U := by
  obtain_dep ⟨f,hf⟩ := hc.hasCofinalSequence
  obtain_dep ⟨δ,hδ⟩ := KP.exists_successor (ZF.modelsKP zf) κ
  have ord := KP.successor_isOrdinal (ZF.modelsKP zf) hf.isLimitOrdinal.1 hδ
  obtain ⟨rule,pr⟩ := rules Z hw factor
  obtain_dep ⟨b,F,K,it,stages⟩ := row_iteration_proper_exists_l Z hw ord rule pr
  obtain_dep ⟨D,hd⟩ := (it.1.conditions.2.2 κ).mp hδ.predecessor_mem
  obtain_dep ⟨V,hv⟩ := (it.1.relations.2.2 κ).mp hδ.predecessor_mem
  exact ⟨δ,b,F,K,D,V,hδ,it,hd,hv,stages,
    fun _ gen => read_reals Z hw rule pr it hc large hd hv gen⟩

#print axioms iteration_capture
#print axioms iterate
end IndexedFactor
end InfinitaryCombinatorics.CountableSupport
