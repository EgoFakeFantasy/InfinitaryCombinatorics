import Formalizations.MeetingMADNegativeInner.RichPoisonRow
import Formalizations.MeetingMADNegativeInner.NativePacketCountable
import Formalizations.MeetingMADNegativeInner.NativeRowPrune

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeMenuNode_d / nativeMenuNode_m (w A U K D T h G x i k r R b Menus) in M using I :=
  ⟪i ∈ w ∧ Formula.satisfies_isFunctionFromTo_iff(x,i,D) ∧
    entry_sat_l(i,k,K) ∧ packetSuccRow_sat_l(w,D,T,x,R) ∧
    packetRow_sat_l(w,k,R) ∧ minRich_sat_l(w,A,U,k,r,R) ∧
    entry_sat_l(i,b,h) ∧ entry_sat_l(i,Menus,G)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MaskNodeCarrier_d / maskNodeCarrier_m (w A U K D T h G x Y) in M using I :=
  ⟪∃ i k r R b Menus, nativeMenuNode_sat_l(w,A,U,K,D,T,h,G,x,i,k,r,R,b,Menus) ∧
    menuMaskCarrier_sat_l(w,A,U,k,r,b,R,Menus,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate IndexedMaskCarrier_d / indexedMaskCarrier_m (w A U K D T s h G E n Y) in M using I :=
  ⟪(∃ x ∈ T, s ⊆ x ∧ entry_sat_l(x,n,E) ∧ maskNodeCarrier_sat_l(w,A,U,K,D,T,h,G,x,Y)) ∨
    ((∀ x ∈ T, s ⊆ x → ¬entry_sat_l(x,n,E)) ∧ Y=w)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeNodePoison_d / nativeNodePoison_m (w A U K D T h G a x Q) in M using I :=
  ⟪∃ i k r R b Menus, nativeMenuNode_sat_l(w,A,U,K,D,T,h,G,x,i,k,r,R,b,Menus) ∧
    indexedPoisonRow_sat_l(w,A,U,k,r,b,i,R,Menus,a,Q)⟫

variable {w A U K D S T s h G P : M.Domain}

/-- Actual descriptors of a successor row agree whenever their source
node is the same, including the width and all menu indices. -/
theorem native_menu_node_unique (hw : M.IsOmega w)
    (kf : M.IsSetFunctionFromTo pairs K w w)
    (hf : M.IsSetFunctionFromTo pairs h w w)
    (gf : M.IsSetFunctionFromTo pairs G w P)
    {x i k r R b Menus i' k' r' R' b' Menus' : M.Domain}
    (a : NativeMenuNode_d pairs w A U K D T h G x i k r R b Menus)
    (a' : NativeMenuNode_d pairs w A U K D T h G x i' k' r' R' b' Menus') :
    i=i' ∧ k=k' ∧ r=r' ∧ R=R' ∧ b=b' ∧ Menus=Menus' := by
  obtain ⟨_,fs,ik,rr,_,mr,ib,im⟩ := a
  obtain ⟨_,fs',ik',rr',_,mr',ib',im'⟩ := a'
  have ei : i=i' := Z.1.eq_of_same_members i i' (fun x => (fs.2.1 x).trans (fs'.2.1 x).symm)
  subst i'
  have ek := kf.1.2 i k k' ik ik'
  subst k'
  have eR := packet_succ_row_unique Z rr rr'
  subst R'
  exact ⟨rfl,rfl,minRich_unique Z hw mr mr',rfl,hf.1.2 i b b' ib ib',gf.1.2 i Menus Menus' im im'⟩

/-- Native model-countable node family: all local poison refinements
are selected together and share ONE genuine old MAD actor. -/
theoremₛ native_poison_choose_rows
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fam : MadFamily_d pairs w A) (ram : RawHomFinite_d pairs w U)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (_kf : M.IsSetFunctionFromTo pairs K w w)
    (hf : M.IsSetFunctionFromTo pairs h w w)
    (gf : M.IsSetFunctionFromTo pairs G w P)
    (menus : ∀ i k b Menus, Entry_d M i k K → Entry_d M i b h → Entry_d M i Menus G →
      M.CardinalLessOrEqual pairs Menus b ∧ ∀ B, M.mem B Menus → M.MemberSubset B k) :
    ∃ a X L P', M.mem a A ∧
      (∀ x, M.mem x X ↔ M.mem x T ∧ M.MemberSubset s x) ∧
      M.IsSetFunctionFromTo pairs L X P' ∧
      ∀ x Q, Entry_d M x Q L → NativeNodePoison_d pairs w A U K D T h G a x Q := by
  obtain_dep ⟨E,inj⟩ := native_packet_countable Z hw alphabet space
  have each x (xt : M.mem x T) (sx : M.MemberSubset s x) : ∃ Y, M.mem Y U ∧
      MaskNodeCarrier_d pairs w A U K D T h G x Y := by
    obtain_dep ⟨r,i,iw,fs,k,ik,R,rr,card,minR⟩ := tree.2.2.2.1 x xt sx
    obtain_dep ⟨b,bw,ib⟩ := hf.2.2 i iw
    obtain_dep ⟨B,BP,iB⟩ := gf.2.2 i iw
    obtain ⟨width,sub⟩ := menus i k b B ik ib iB
    obtain_dep ⟨Y,carrier⟩ := menu_mask_carrier_exists Z hw sel ram minR.1 width sub
    exact ⟨Y,carrier.1,i,k,r,R,b,B,⟨iw,fs,ik,rr,card,minR,ib,iB⟩,carrier⟩
  let ρ := ((((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push T).push s).push h).push G).push E
  let φ : BinarySchema 10 := {code := closedₛ indexedMaskCarrier_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read n Y : φ.denote ρ n Y ↔ IndexedMaskCarrier_d pairs w A U K D T s h G E n Y :=
    readₛ indexedMaskCarrier_sat_l pairs Z.1 ((ρ.push n).push Y)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,Fbook⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := U) (by
    intro n nw
    by_cases ex : ∃ x, M.mem x T ∧ M.MemberSubset s x ∧ Entry_d M x n E
    · obtain_dep ⟨x,xt,sx,xn⟩ := ex
      obtain_dep ⟨Y,YU,data⟩ := each x xt sx
      exact ⟨Y,YU,(read n Y).mpr (.inl ⟨x,xt,sx,xn,data⟩)⟩
    · exact ⟨w,sel.free.ultra.1.2.1,(read n w).mpr (.inr ⟨fun x xt sx xn => ex ⟨x,xt,sx,xn⟩,fun _ => Iff.rfl⟩)⟩)
  obtain_dep ⟨H,a,C,J,HU,aA,inf,JU,cLaw,jLaw,tail,spacing⟩ :=
    selective_shared_anchor_actor Z hw sel fam fn
  obtainₛ X,xLaw := ⟪x ∈ T | s ⊆ x⟫
  obtain_dep ⟨P',pow⟩ := ZF.exists_powerSet zf D
  let η := (((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push T).push h).push G).push a
  let ψ : BinarySchema 9 := {code := closedₛ nativeNodePoison_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read' x Q : ψ.denote η x Q ↔ NativeNodePoison_d pairs w A U K D T h G a x Q :=
    readₛ nativeNodePoison_sat_l pairs Z.1 ((η.push x).push Q)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨L,lf,Lbook⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := X) (Y := P') (by
    intro x xX
    obtain ⟨xt,sx⟩ := (xLaw x).mp xX
    obtain_dep ⟨n,nw,xn⟩ := inj.1.2.2 x (tree.1.1 x xt)
    obtain_dep ⟨Y,YU,nY⟩ := fn.2.2 n nw
    have desc : MaskNodeCarrier_d pairs w A U K D T h G x Y := by
      rcases (read n Y).mp (Fbook n Y nY) with ⟨y,_,_,yn,data⟩ | ⟨no,_⟩
      · exact (inj.2 y x n yn xn) ▸ data
      · exact (no x xt sx xn).elim
    obtain_dep ⟨i,k,r,R,b,B,node,carrier⟩ := desc
    obtain_dep ⟨Q,qgood⟩ := native_poison_mask_row Z hw sel node.1 node.2.2.2.2.2.1 node.2.2.2.2.1
      carrier (tail n Y nY) aA inf JU cLaw jLaw spacing
    have qD : M.MemberSubset Q D := fun p hp =>
      ((node.2.2.2.1 p).mp (qgood.1 p hp)).1
    exact ⟨Q,(pow Q).mpr qD,(read' x Q).mpr ⟨i,k,r,R,b,B,node,qgood⟩⟩)
  exact ⟨a,X,L,P',aA,xLaw,lf,fun x Q xQ => (read' x Q).mp (Lbook x Q xQ)⟩

#print axioms native_poison_choose_rows
end Formalizations.MeetingMADNegativeInner
