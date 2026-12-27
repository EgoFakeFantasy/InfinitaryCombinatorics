import Formalizations.MeetingMADNegativeInner.NativeGraft

/-!
# Every actual branch of a native graft lies in one selected child tree

The argument uses actual finite restrictions and the model's ordinal
comparison, so it also covers all internally finite, externally
nonstandard lengths.
-/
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

theoremₛ native_same_domain_subset {n D x y}
    (fx : M.IsSetFunctionFromTo pairs x n D) (fy : M.IsSetFunctionFromTo pairs y n D)
    (sub : M.MemberSubset x y) : x=y := by
  apply Z.1.eq_of_same_members x y
  intro p
  refine ⟨sub p,?_⟩
  intro py
  obtain_dep ⟨i,a,pair⟩ := fy.1.1 p py
  have ia : Entry_d M i a y := ⟨p,pair,py⟩
  obtain_dep ⟨b,_,ib⟩ := fx.2.2 i (fy.input_mem_of_pairMember ia)
  obtain_dep ⟨q,code,qx⟩ := ib
  have eq := fy.1.2 i a b ia ⟨q,code,sub q qx⟩
  subst b
  exact (pairs.unique code pair) ▸ qx

theoremₛ native_restriction_mono {w D g n m x y}
    (fn : M.IsSetFunctionFromTo pairs g w D)
    (nw : M.MemberSubset n w)
    (hx : M.IsRestrictionOf pairs x g n) (hy : M.IsRestrictionOf pairs y g m)
    (nm : M.MemberSubset n m) : M.MemberSubset x y := by
  have fx := hx.isSetFunctionFromTo fn nw
  intro p hp
  obtain_dep ⟨i,a,pair⟩ := fx.1.1 p hp
  obtain_dep ⟨hi,ia⟩ := (hx.2 i a).mp ⟨p,pair,hp⟩
  obtain_dep ⟨q,code,qy⟩ := (hy.2 i a).mpr ⟨nm i hi,ia⟩
  exact ((pairs).unique code pair) ▸ qy

variable {w D S T s R F P Q g : M.Domain}

theoremₛ native_graft_branch (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) (hs : M.mem s S)
    (_fnF : M.IsSetFunctionFromTo pairs F R P)
    (good : ∀ a Y, Entry_d M a Y F →
      ∃ u, Fseq_end_d pairs w u s a ∧ Tree_d (M := M) S Y ∧
        M.mem u Y ∧ ∀ x, M.mem x Y → M.MemberSubset x u ∨ M.MemberSubset u x)
    (graft : ∀ x, M.mem x Q ↔ ∃ a Y, Entry_d M a Y F ∧ M.mem x Y)
    (desc : ∀ a Y u, Entry_d M a Y F → Fseq_end_d pairs w u s a →
      ∀ x, M.MemberSubset u x → (M.mem x Q ↔ M.mem x Y))
    (fn : M.IsSetFunctionFromTo pairs g w D)
    (branch : ∀ n, M.mem n w → ∀ x, M.IsRestrictionOf pairs x g n → M.mem x Q) :
    ∃ a Y u, Entry_d M a Y F ∧ Fseq_end_d pairs w u s a ∧
      (∃ n, M.mem n w ∧ M.IsRestrictionOf pairs u g n) ∧
      ∀ n, M.mem n w → ∀ x, M.IsRestrictionOf pairs x g n → M.mem x Y := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨l,succ,hl⟩ := hw.1.2 n hn
  have lw := (hw.isOrdinal kp).transitive.memberSubset hl
  obtain_dep ⟨v,rest⟩ := ZF.exists_restriction zf pairs g l
  have fv := rest.isSetFunctionFromTo fn lw
  have vq := branch l hl v rest
  obtain_dep ⟨a,Y,ay,vy⟩ := (graft v).mp vq
  obtain_dep ⟨u,ext,ty,uy,compare⟩ := good a Y ay
  obtain_dep ⟨m,j,ext'⟩ := ext
  have ej := ext'.prefix_sequence.2.2.2.eq Z.1 fs.2.1
  subst j
  have em := ext'.length_successor.eq Z.1 succ
  subst m
  have ext : Fseq_end_d pairs w u s a := ⟨l,n,ext'⟩
  obtain_dep ⟨k,hk,fu⟩ := (space u).mp (ty.1 u uy)
  have ek := fu.2.1.eq Z.1 ext'.source.2.2.2
  subst k
  have vu : v=u := (compare v vy).elim
    (native_same_domain_subset Z fv fu)
    (fun sub => (native_same_domain_subset Z fu fv sub).symm)
  subst v
  refine ⟨a,Y,u,ay,ext,⟨l,hl,rest⟩,?_⟩
  intro i hi x ix
  have iw := (hw.isOrdinal kp).transitive.memberSubset hi
  have fx := ix.isSetFunctionFromTo fn iw
  have xs : M.mem x S := (space x).mpr ⟨i,hi,fx⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi l hl with eq | il | li
  · have e := Z.1.eq_of_same_members i l eq
    subst i
    have sub := native_restriction_mono Z fn lw ix rest (fun _ h => h)
    exact ty.2 u uy x xs sub
  · have sub := native_restriction_mono Z fn iw ix rest (((hw.isOrdinal kp).mem hl).transitive.memberSubset il)
    exact ty.2 u uy x xs sub
  have sub := native_restriction_mono Z fn lw rest ix (((hw.isOrdinal kp).mem hi).transitive.memberSubset li)
  exact (desc a Y u ay ext x sub).mp (branch i hi x ix)

#print axioms native_graft_branch
end Formalizations.MeetingMADNegativeInner

