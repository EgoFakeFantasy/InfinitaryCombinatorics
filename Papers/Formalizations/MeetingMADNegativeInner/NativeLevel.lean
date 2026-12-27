import Formalizations.MeetingMADNegativeInner.NativeFrontCode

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
variable {w A U K D S T s : M.Domain}

theoremₛ native_rank_child (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s)
    {x} (xt : M.mem x T) (sx : M.MemberSubset s x) :
    ∃ a y, M.mem y T ∧ Fseq_end_d pairs w y x a := by
  obtain_dep ⟨r,i,hi,fs,k,ik,R,rr,card,minR⟩ := tree.2.2.2.1 x xt sx
  obtain_dep ⟨a,ar⟩ := richAt_nonempty Z hw free minR.1
  obtain_dep ⟨ad,y,yt,end'⟩ := (rr a).mp ar
  exact ⟨a,y,yt,end'⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeLevelExtend_d / nativeLevelExtend_m (w D T s j) in M using I :=
  ⟪∀ x ∈ T, s ⊆ x → (∃ i ∈ w,
    Formula.satisfies_isFunctionFromTo_iff(x,i,D) ∧ i ⊆ j) →
      ∃ y ∈ T, x ⊆ y ∧ Formula.satisfies_isFunctionFromTo_iff(y,j,D)⟫

theoremₛ native_extend_level (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s) :
    ∀ j, M.mem j w → NativeLevelExtend_d pairs w D T s j := by
  apply hw.induction (NativeLevelExtend_d pairs w D T s)
  · obtainₛ C,law := ⟪j ∈ w | nativeLevelExtend_sat_l(w,D,T,s,j)⟫ using pairs
    exact ⟨C,law⟩
  · intro o empty x xt sx
    rintro ⟨i,hi,fx,io⟩
    have eq := Z.1.eq_of_same_members i o (fun t => ⟨io t,fun ht => (empty t ht).elim⟩)
    subst i
    exact ⟨x,xt,fun _ h => h,fx⟩
  intro j hj ih l jl x xt sx
  rintro ⟨i,hi,fx,il⟩
  obtain_dep ⟨l',succ,hl⟩ := hw.1.2 j hj
  have el := jl.eq Z.1 succ
  subst l'
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi l hl with e | lt | gt
  · have eq := Z.1.eq_of_same_members i l e
    subst i
    exact ⟨x,xt,fun _ h => h,fx⟩
  · have ij : M.MemberSubset i j := by
      rcases (jl i).mp lt with ij | eq
      · exact ((hw.isOrdinal kp).mem hj).transitive.memberSubset ij
      · exact fun t ht => (eq t).mp ht
    obtain_dep ⟨y,yt,xy,fy⟩ := ih x xt sx ⟨i,hi,fx,ij⟩
    obtain_dep ⟨a,z,zt,end'⟩ := native_rank_child Z hw free tree yt (fun p hp => xy p (sx p hp))
    obtain_dep ⟨m,hm,fz⟩ := (space z).mp (tree.1.1 z zt)
    obtain_dep ⟨n,j',ext⟩ := end'
    have ej := ext.prefix_sequence.2.2.2.eq Z.1 fy.2.1
    subst j'
    have en := ext.length_successor.eq Z.1 jl
    subst n
    have em := fz.2.1.eq Z.1 ext.source.2.2.2
    subst m
    have yz := Fseq_end_d.subset_l pairs (show Fseq_end_d pairs w z y a from ⟨l,j,ext⟩)
    exact ⟨z,zt,fun p hp => yz p (xy p hp),fz⟩
  exact (KP.mem_irrefl_d kp l (il l gt)).elim

#print axioms native_rank_child
#print axioms native_extend_level
end Formalizations.MeetingMADNegativeInner


