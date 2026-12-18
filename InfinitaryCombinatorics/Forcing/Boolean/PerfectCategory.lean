import InfinitaryCombinatorics.Forcing.Boolean.PerfectLocalization

/-! The full category spectrum and localization in perfect-tree extensions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate PerfectFour_d / perfectFour_m () bound in M using I :=
  ⟪∃ w k c P S N, baseValues_sat_l(w,k,c,P) ∧ spectrum_sat_l(w,S,N,k,k,k,k) ∧
    diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,k) ∧ antiAll_sat_l(w,k) ∧
    omegaSplitAt_sat_l(w,k) ∧ ∀ h, growing_sat_l(w,h) →
      locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,k)⟫

def perfectFour : Sentence := ⟨perfectFour_m,perfectFour_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z

theoremₛ equal_between {k t : M.Domain} (ord : M.IsOrdinal k)
    (left : k = t ∨ M.mem k t) (right : t = k ∨ M.mem t k) : t = k := by
  rcases right with eq | lt
  · exact eq
  rcases left with eq | gt
  · exact eq.symm
  exact (KP.mem_irrefl_d kp k (ord.transitive t lt k gt)).elim

/-- Use d ≤ cof(M) ≤ d(Loc), b ≤ non(M) ≤ cof(M), then
s ≤ sω ≤ non(M) to determine the remaining minima. -/
theoremₛ perfect_four (η : Env M 0)
    (sat : Formula.satisfies η (joint BinaryTree.terminal Narrow.traceOne).formula) :
    Formula.satisfies η perfectFour.formula := by
  obtain ⟨old,trace⟩ := (joint_iff η BinaryTree.terminal Narrow.traceOne).mp sat
  obtain_dep ⟨w,k,c,P,base,b,d,s⟩ := (BinaryTree.terminal_sat_l pairs Z.1 η).mp old
  have ⟨hw,_,_,py,card⟩ := base
  have one := (read_cardinals Z base).1
  have bn := bound_at Z hw b
  have dn := dom_at Z hw d
  obtain ⟨⟨S,N,space,ad,cv⟩,dd,_⟩ := low_cover Z hw py card one bn (.inl dn)
  obtain_dep ⟨_,_,n,l,_,_,hn,cof⟩ := BaireCategory.existence Z hw space py card
  obtain_dep ⟨h,width,_⟩ := Narrow.successor_width Z hw
  have loc := trace_all Z hw one dn η trace (t := h) ⟨width.1.1,width.2⟩
  have lk := equal_between Z one.1.1 (d_le_cof Z hw space d cof)
    (cof_le_loc Z hw space cof d width.1.1 loc).1
  subst l
  have nk := equal_between Z one.1.1 (b_le_non Z hw space b hn) (non_le_cof Z hw space hn cof)
  subst n
  obtain_dep ⟨t,ht⟩ := simultaneous_min Z hw space hn
  have tk := equal_between Z one.1.1 (split_le_simultaneous Z hw (split_at Z hw s) ht)
    (simultaneous_le_non Z hw space ht hn)
  subst t
  have db := (difference_iff Z hw space k).1.mp hn
  exact (perfectFour_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,base,⟨space,ad,cv,hn,cof⟩,
    db,dd,anti_all Z hw db dd,ht,fun g grow =>
      ⟨low_localization Z hw one bn g grow,trace_all Z hw one dn η trace grow⟩⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
