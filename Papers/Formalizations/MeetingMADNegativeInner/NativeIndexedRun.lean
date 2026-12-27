import YesMetaZFC.SetTheory.DependentChoice
import Formalizations.MeetingMADNegativeInner.NativeFusionCode

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate PacketIndexedStep_d / packetIndexedStep_m (E i T Q) in M :=
  ⟪∃ a, kpair_sat_l(a,i,T) ∧ entry_sat_l(a,Q,E)⟫

variable (M : Structure.{u}) in
set_predicate PacketRunIndex_d / packetRunIndex_m (F i) in M :=
  ⟪∀ a, entry_sat_l(i,a,F) → ∃ T, kpair_sat_l(a,i,T)⟫

variable (M : Structure.{u}) in
set_predicate PacketRunValue_d / packetRunValue_m (F i T) in M :=
  ⟪∃ a, entry_sat_l(i,a,F) ∧ kpair_sat_l(a,i,T)⟫

variable {w C E p : M.Domain}

/-- Actual native dependent recursion with an explicit finite stage.
The relation E is an actual model set, and no external omega
recursion or standardness assumption is needed. -/
theoremₛ native_indexed_run
    (hw : M.IsOmega w) (hp : M.mem p C)
    (serial : ∀ i, M.mem i w → ∀ T, M.mem T C →
      ∃ Q, M.mem Q C ∧ PacketIndexedStep_d M E i T Q) :
    ∃ H, M.IsSetFunctionFromTo pairs H w C ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o p H) ∧
      ∀ i j T Q, M.SuccessorOf j i → Entry_d M i T H → Entry_d M j Q H →
        PacketIndexedStep_d M E i T Q := by
  obtainₛ W,prod := ⟪w × C⟫ using pairs
  obtainₛ R,graph,edge := ⟪a,b ∈ W | ∃ i j T Q, kpair_sat_l(a,i,T) ∧
    kpair_sat_l(b,j,Q) ∧ Formula.satisfies_isSuccessor_iff(j,i) ∧ entry_sat_l(a,Q,E)⟫ using pairs
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨a,ap⟩ := pairs.total o p
  have aw := (prod a).mpr ⟨o,ho,p,hp,ap⟩
  obtain_dep ⟨F,fn,init,step⟩ := ZFC.dependent_choice_l pairs Z hw aw (by
    intro a aw
    obtain_dep ⟨i,hi,T,ht,at0⟩ := (prod a).mp aw
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨Q,qc,b,bt,bq⟩ := serial i hi T ht
    have eq := pairs.unique at0 bt
    subst b
    obtain_dep ⟨v,vq⟩ := pairs.total j Q
    have vw := (prod v).mpr ⟨j,hj,Q,qc,vq⟩
    exact ⟨v,vw,(edge a v).mpr ⟨aw,vw,i,j,T,Q,at0,vq,ij,bq⟩⟩)
  have index : ∀ i, M.mem i w → PacketRunIndex_d M F i := by
    apply hw.induction (PacketRunIndex_d M F)
    · obtainₛ L,law := ⟪i ∈ w | packetRunIndex_sat_l(F,i)⟫
      exact ⟨L,law⟩
    · intro e eo b eb
      have eq := Z.1.eq_of_same_members e o (fun x => ⟨fun h => (eo x h).elim,fun h => (empty x h).elim⟩)
      subst e
      have ea := fn.1.2 o b a eb (init o empty)
      subst b
      exact ⟨p,ap⟩
    intro i hi ih j ij b jb
    obtain_dep ⟨v,_,iv⟩ := fn.2.2 i hi
    obtain_dep ⟨T,vt⟩ := ih v iv
    obtain_dep ⟨_,_,i',j',T',Q,vt',bq,succ,_⟩ := (edge v b).mp (step i j v b ij iv jb)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt' vt
    have eq := succ.eq Z.1 ij
    subst j'
    exact ⟨Q,bq⟩
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ packetRunValue_m (.bound 2) (.bound 1) .newest }
  have read i T : φ.denote ρ i T ↔ PacketRunValue_d M F i T :=
    readₛ packetRunValue_sat_l M Z.1 ((ρ.push i).push T) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,hfn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := C) (by
    intro i hi
    obtain_dep ⟨v,vw,iv⟩ := fn.2.2 i hi
    obtain_dep ⟨T,vt⟩ := index i hi v iv
    obtain_dep ⟨i',hi',T',tc,code⟩ := (prod v).mp vw
    have eq := kpair_injective_l M code vt
    exact ⟨T,eq.2 ▸ tc,(read i T).mpr ⟨v,iv,vt⟩⟩)
  refine ⟨H,hfn,?_,?_⟩
  · intro e eo
    have eq := Z.1.eq_of_same_members e o (fun x => ⟨fun h => (eo x h).elim,fun h => (empty x h).elim⟩)
    subst e
    obtain_dep ⟨T,_,ot⟩ := hfn.2.2 o ho
    obtain_dep ⟨v,ov,vt⟩ := (read o T).mp (law o T ot)
    have e := fn.1.2 o v a ov (init o empty)
    subst v
    exact (kpair_injective_l M vt ap).2 ▸ ot
  intro i j T Q ij it jq
  obtain_dep ⟨a,ia,at0⟩ := (read i T).mp (law i T it)
  obtain_dep ⟨b,jb,bq⟩ := (read j Q).mp (law j Q jq)
  obtain_dep ⟨_,_,i',j',T',Q',at0',bq',ij',aq⟩ := (edge a b).mp (step i j a b ij ia jb)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M at0' at0
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M bq' bq
  exact ⟨a,at0,aq⟩

#print axioms native_indexed_run
end Formalizations.MeetingMADNegativeInner



