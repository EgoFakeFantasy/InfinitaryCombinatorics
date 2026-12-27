import Formalizations.MeetingMADNegativeInner.NativeLevelLabels
import Formalizations.MeetingMADNegativeInner.NativeReadInterface
import Formalizations.MeetingMADNegativeInner.NativeLevelDense

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate PacketNodeRead_d / packetNodeRead_m (w C R H e x Q) in M :=
  ⟪∀ n ∈ w, entry_sat_l(x,n,e) →
    ∀ i, (i ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(i,n)) →
      ∃ v ∈ w, Narrow.decides_sat_l(C,R,H,i,v,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketReadFront_d / packetReadFront_m (w A U K D S C R H e T B x Q) in M using I :=
  ⟪packetFront_sat_l(w,A,U,K,D,S,T,B,x,Q) ∧ Q ∈ C ∧ packetNodeRead_sat_l(w,C,R,H,e,x,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketReadLevel_d / packetReadLevel_m (w A U K D S C R H e T B s j Q) in M using I :=
  ⟪packetLevelFront_sat_l(w,A,U,K,D,S,T,B,s,j,Q) ∧
    ∀ x ∈ Q, s ⊆ x → Formula.satisfies_isFunctionFromTo_iff(x,j,D) →
      ∃ Y ∈ C, x ∈ Y ∧ packetNodeRead_sat_l(w,C,R,H,e,x,Y) ∧
        ∀ z ∈ Q, x ⊆ z → z ∈ Y⟫

variable {w A U K D S C R H e T B s j L : M.Domain}

theoremₛ native_read_label_choice
    (all : ∀ x, M.mem x L → ∃ Q, PacketReadFront_d pairs w A U K D S C R H e T B x Q) :
    ∃ P F, M.IsSetFunctionFromTo pairs F L P ∧
      ∀ x Y, Entry_d M x Y F → PacketReadFront_d pairs w A U K D S C R H e T B x Y := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf T
  let ρ := ((((((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push C).push R).push H).push e).push T).push B
  let φ : BinarySchema 12 := {
    code := closedₛ packetReadFront_m (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x Y : φ.denote ρ x Y ↔ PacketReadFront_d pairs w A U K D S C R H e T B x Y :=
    readₛ packetReadFront_sat_l pairs Z.1 ((ρ.push x).push Y)
      (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := P) (by
    intro x xl
    obtain_dep ⟨Y,front⟩ := all x xl
    exact ⟨Y,(pow Y).mpr front.1.2.1,(read x Y).mpr front⟩)
  exact ⟨P,F,fn,fun x Y xy => (read x Y).mp (law x Y xy)⟩

theoremₛ native_read_level
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w)
    (slen : ∃ i, M.mem i w ∧ M.IsSetFunctionFromTo pairs s i D ∧ M.MemberSubset i j)
    (nodeFront : ∀ y, M.mem y T → M.MemberSubset s y →
      M.IsSetFunctionFromTo pairs y j D →
      ∃ Q, PacketReadFront_d pairs w A U K D S C R H e T B y Q) :
    ∃ Q, PacketReadLevel_d pairs w A U K D S C R H e T B s j Q := by
  obtainₛ L,level := ⟪y ∈ T | s ⊆ y ∧ Formula.satisfies_isFunctionFromTo_iff(y,j,D)⟫ using pairs
  obtain_dep ⟨P,F,fn,good⟩ := native_read_label_choice Z (L := L) (H := H) (e := e)
    (C := C) (R := R) (T := T) (B := B) (by
      intro y yl
      obtain ⟨yt,sy,fy⟩ := (level y).mp yl
      exact nodeFront y yt sy fy)
  obtain_dep ⟨Q,front,desc⟩ := native_level_front_with_labels Z hw space free tree hj slen
    (native_splice_budget Z hw) level fn (fun y Y yY => (good y Y yY).1)
  refine ⟨Q,front,?_⟩
  intro x xq sx fx
  have xl := (level x).mpr ⟨front.2.1 x xq,sx,fx⟩
  obtain_dep ⟨Y,_,xY⟩ := fn.2.2 x xl
  have label := good x Y xY
  exact ⟨Y,label.2.1,label.1.1.2.1,label.2.2,fun z zq xz => (desc x Y xY z xz).mp zq⟩

#print axioms native_read_label_choice
#print axioms native_read_level
end Formalizations.MeetingMADNegativeInner
