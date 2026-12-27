import Formalizations.MeetingMADNegativeInner.NativeMenuRows
import Formalizations.MeetingMADNegativeInner.NativePacketUniformCone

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeUniformPoison_d / nativeUniformPoison_m (w A U K D S h G o T) in M using I :=
  ⟪∃ t a, budgetTree_sat_l(w,A,U,K,D,S,T,t) ∧
    packetUniformSmall_sat_l(w,A,U,K,D,T,t,o) ∧
    nativeTreePoison_sat_l(w,A,U,K,D,T,t,h,G,a)⟫

variable {w A U K D S C R top h G P J o T s a : M.Domain}

theoremₛ native_poison_uniform_cone
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s) (ho : M.mem o w)
    (poison : NativeTreePoison_d pairs w A U K D T s h G a) :
    ∃ Q v, BudgetTree_d pairs w A U K D S Q v ∧ M.MemberSubset Q T ∧
      PacketUniformSmall_d pairs w A U K D Q v o ∧
      NativeTreePoison_d pairs w A U K D Q v h G a := by
  obtain_dep ⟨v,hv,sv,small⟩ := packet_uniform_small_node Z hw space tree ho
  obtain_dep ⟨Q,new,sub,cone⟩ := packet_cone_above Z hw space tree hv sv
  refine ⟨Q,v,new,sub,?_,poison.1,?_⟩
  · intro u hu vu
    obtain_dep ⟨l,hl,n,hn,fv,fu,ln,f,ranks,bound⟩ := small u (sub u hu) vu
    refine ⟨l,hl,n,hn,fv,fu,ln,f,⟨ranks.1,?_⟩,bound⟩
    intro i hi no r ir
    obtain_dep ⟨x,xt,rest,vx,rank⟩ := ranks.2 i hi no r ir
    have xq := (cone x).mpr ⟨xt,Or.inr vx⟩
    have rank' := packet_rank_of_same_desc Z rank (fun a z end' =>
      ⟨fun zt => (cone z).mpr ⟨zt,Or.inr (fun p hp =>
        (Fseq_end_d.subset_l pairs end') p (vx p hp))⟩,sub z⟩)
    exact ⟨x,xq,rest,vx,rank'⟩
  intro x xq vx i k r R b Menus node p pr B bB
  obtain ⟨hi,fx,ik,row,card,minR,ib,iM⟩ := node
  have oldRow : PacketSuccRow_d pairs w D T x R := by
    intro c
    refine (row c).trans (and_congr Iff.rfl ⟨?_,?_⟩)
    · rintro ⟨z,zq,ext⟩
      exact ⟨z,sub z zq,ext⟩
    rintro ⟨z,zt,ext⟩
    exact ⟨z,(cone z).mpr ⟨zt,Or.inr (fun p hp =>
      (Fseq_end_d.subset_l pairs ext) p (vx p hp))⟩,ext⟩
  exact poison.2 x (sub x xq) (fun p hp => vx p (sv p hp)) i k r R b Menus
    ⟨hi,fx,ik,oldRow,card,minR,ib,iM⟩ p pr B bB

theoremₛ native_uniform_poison_dense
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fam : MadFamily_d pairs w A) (ram : RawHomFinite_d pairs w U)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (hb : DyadicBudget_d pairs w h)
    (gf : M.IsSetFunctionFromTo pairs G w P)
    (menus : ∀ i k b Menus, Entry_d M i k K → Entry_d M i b h → Entry_d M i Menus G →
      M.CardinalLessOrEqual pairs Menus b ∧ ∀ B, M.mem B Menus → M.MemberSubset B k)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {𝒢 : M.Domain → Prop} (gen : Generic_d M C R C 𝒢) (ho : M.mem o w) :
    ∃ T, 𝒢 T ∧ NativeUniformPoison_d pairs w A U K D S h G o T := by
  let ρ := (((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push h).push G).push o
  let φ : UnarySchema 9 := {
    code := closedₛ nativeUniformPoison_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read T : φ.denote ρ T ↔ NativeUniformPoison_d pairs w A U K D S h G o T :=
    readₛ nativeUniformPoison_sat_l pairs Z.1 (ρ.push T)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices hh : ∃ T, 𝒢 T ∧ φ.denote ρ T from by
    obtain_dep ⟨T,hT,law⟩ := hh
    exact ⟨T,hT,(read T).mp law⟩
  apply Mathias.meet Z gen φ ρ
  intro T tc
  obtain_dep ⟨s,tree⟩ := ((pos.2.1 T).mp tc).2
  obtain_dep ⟨Q,a,qt,qT,poison⟩ := native_tree_poison Z hw sel fam ram alphabet space tree arity hb gf menus
  obtain_dep ⟨V,v,vt,vQ,uniform,hit⟩ := native_poison_uniform_cone Z hw space qt ho poison
  have vc := (pos.2.1 V).mpr ⟨vt.1.1,v,vt⟩
  exact ⟨V,vc,(pos.2.2.2.1 V T).mpr ⟨vc,tc,fun p hp => qT p (vQ p hp)⟩,
    (read V).mpr ⟨v,a,vt,uniform,hit⟩⟩

#print axioms native_poison_uniform_cone
#print axioms native_uniform_poison_dense
end Formalizations.MeetingMADNegativeInner
