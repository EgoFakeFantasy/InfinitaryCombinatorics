import Formalizations.MeetingMADNegativeInner.NativeLevel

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
variable {w A U K D S T s j L F P : M.Domain}

theorem native_domain_subset {x y i j D}
    (fx : M.IsSetFunctionFromTo pairs x i D)
    (fy : M.IsSetFunctionFromTo pairs y j D)
    (sub : M.MemberSubset x y) : M.MemberSubset i j := by
  intro a ha
  obtain_dep ⟨b,_,ab⟩ := fx.2.2 a ha
  obtain_dep ⟨p,code,px⟩ := ab
  exact fy.input_mem_of_pairMember ⟨p,code,sub p px⟩

theoremₛ native_len_child_le (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    {x i y a} (fx : M.IsSetFunctionFromTo pairs x i D)
    (ys : M.mem y S) (ij : M.mem i j)
    (_ih : M.mem i w) (hj : M.mem j w) (ext : Fseq_end_d pairs w y x a) :
    ∃ l, M.mem l w ∧ M.IsSetFunctionFromTo pairs y l D ∧ M.MemberSubset l j := by
  obtain_dep ⟨l,hl,fy⟩ := (space y).mp ys
  obtain_dep ⟨m,i',en⟩ := ext
  have ei := en.prefix_sequence.2.2.2.eq Z.1 fx.2.1
  subst i'
  have em := fy.2.1.eq Z.1 en.source.2.2.2
  subst m
  refine ⟨l,hl,fy,?_⟩
  intro t ht
  rcases (en.length_successor t).mp ht with ti | eq
  · exact ((hw.isOrdinal kp).mem hj).transitive i ij t ti
  · exact (Z.1.eq_of_same_members t i eq).symm ▸ ij

theoremₛ native_level_union
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w)
    (slen : ∃ i, M.mem i w ∧ M.IsSetFunctionFromTo pairs s i D ∧ M.MemberSubset i j)
    (level : ∀ x, M.mem x L ↔ M.mem x T ∧ M.MemberSubset s x ∧
      M.IsSetFunctionFromTo pairs x j D)
    (fn : M.IsSetFunctionFromTo pairs F L P)
    (good : ∀ x Y, Entry_d M x Y F →
      M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y x) :
    ∃ Q, Tree_d (M := M) S Q ∧ M.MemberSubset Q T ∧ M.mem s Q ∧
      (∀ x, M.mem x Q ↔ ∃ y Y, Entry_d M y Y F ∧ M.mem x Y) ∧
      (∀ x, M.mem x T → M.MemberSubset s x →
        ∀ i, M.mem i w → M.IsSetFunctionFromTo pairs x i D →
          M.MemberSubset i j → M.mem x Q) ∧
      (∀ y Y, Entry_d M y Y F → ∀ x, M.MemberSubset y x →
        (M.mem x Q ↔ M.mem x Y)) := by
  obtain_dep ⟨G,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtainₛ Q,union := ⟪⋃ G⟫
  have mem x : M.mem x Q ↔ ∃ y Y, Entry_d M y Y F ∧ M.mem x Y := by
    constructor
    · intro xq
      obtain_dep ⟨Y,yg,xy⟩ := (union x).mp xq
      obtain_dep ⟨y,yY⟩ := (ran Y).mp yg
      exact ⟨y,Y,yY,xy⟩
    rintro ⟨y,Y,yY,xy⟩
    exact (union x).mpr ⟨Y,(ran Y).mpr ⟨y,yY⟩,xy⟩
  have sub : M.MemberSubset Q T := by
    intro x xq
    obtain_dep ⟨y,Y,yY,xy⟩ := (mem x).mp xq
    exact (good y Y yY).1 x xy
  have qt : Tree_d (M := M) S Q := by
    refine ⟨fun x xq => tree.1.1 x (sub x xq),?_⟩
    intro x xq v vs vx
    obtain_dep ⟨y,Y,yY,xy⟩ := (mem x).mp xq
    exact (mem v).mpr ⟨y,Y,yY,(good y Y yY).2.1.2 x xy v vs vx⟩
  have early x (xt : M.mem x T) (sx : M.MemberSubset s x) i
      (hi : M.mem i w) (fx : M.IsSetFunctionFromTo pairs x i D)
      (ij : M.MemberSubset i j) : M.mem x Q := by
    obtain_dep ⟨y,yt,xy,fy⟩ := native_extend_level Z hw space free tree j hj x xt sx ⟨i,hi,fx,ij⟩
    have yl := (level y).mpr ⟨yt,fun p hp => xy p (sx p hp),fy⟩
    obtain_dep ⟨Y,_,yY⟩ := fn.2.2 y yl
    have h := (good y Y yY).2
    exact (mem x).mpr ⟨y,Y,yY,h.1.2 y h.2.1 x (tree.1.1 x xt) xy⟩
  obtain_dep ⟨i,hi,fs,ij⟩ := slen
  refine ⟨Q,qt,sub,early s tree.2.1 (fun _ h => h) i hi fs ij,mem,early,?_⟩
  intro y Y yy x yx
  constructor
  · intro xq
    obtain_dep ⟨v,V,vV,xV⟩ := (mem x).mp xq
    have hg := (good v V vV).2
    have fy := ((level y).mp (fn.input_mem_of_pairMember yy)).2.2
    have fv := ((level v).mp (fn.input_mem_of_pairMember vV)).2.2
    have e : y=v := by
      rcases (hg.2.2.1 x xV).2 with xv | vx
      · exact native_same_domain_subset Z fy fv (fun p hp => xv p (yx p hp))
      · exact (native_prefix_compare Z hw space ((space y).mpr ⟨j,hj,fy⟩)
          ((space v).mpr ⟨j,hj,fv⟩) (qt.1 x xq) yx vx).elim
          (native_same_domain_subset Z fy fv)
          (fun hv => (native_same_domain_subset Z fv fy hv).symm)
    subst v
    exact (fn.1.2 y V Y vV yy) ▸ xV
  intro xy
  exact (mem x).mpr ⟨y,Y,yy,xy⟩

#print axioms native_domain_subset
#print axioms native_len_child_le
#print axioms native_level_union
end Formalizations.MeetingMADNegativeInner
