import CantorExclusive

/-! Positive remainders and the exceptional columns of a clopen. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

/-- A quantitative witness to positivity of C outside the open U. -/
set_predicate Heavy_d / heavy_m (w P U C d) in M using J :=
  ⟪¬ ∃ V, open_sat_l(w,P,V) ∧ light_sat_l(w,P,d,V) ∧
    ∀ x ∈ C, x ∉ U → x ∈ V⟫

set_predicate Rich_d / rich_m (w P U C) in M using J :=
  ⟪∃ d ∈ w, Heavy_d(w,P,U,C,d)⟫

set_predicate Bad_d / bad_m (w P U C E k j) in M using J :=
  ⟪∃ A, cell_sat_l(C,E,k,j,A) ∧ ¬ Rich_d(w,P,U,A)⟫
end

theoremₛ rich_iff (cp : M.MemberSubset C P)
    (diff : ∀ x, M.mem x X ↔ M.mem x C ∧ ¬ M.mem x U) :
    Rich_d pairs w P U C ↔ ¬ Null_d pairs w P X := by
  constructor
  · rintro ⟨d,hd,heavy⟩ h
    obtain_dep ⟨V,op,l,sub⟩ := h.2 d hd
    exact heavy ⟨V,op,l,fun x xc xu => sub x ((diff x).mpr ⟨xc,xu⟩)⟩
  intro big
  apply Classical.byContradiction
  intro none
  apply big
  refine ⟨fun x hx => cp x ((diff x).mp hx).1,?_⟩
  intro d hd
  apply Classical.byContradiction
  intro no
  refine none ⟨d,hd,?_⟩
  rintro ⟨V,op,l,sub⟩
  exact no ⟨V,op,l,fun x hx => (sub x ((diff x).mp hx).1) ((diff x).mp hx).2⟩

theoremₛ rich_point (hw : M.IsOmega w) (rich : Rich_d pairs w P U C) :
    ∃ x, M.mem x C ∧ ¬ M.mem x U := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨d,_,heavy⟩ := rich
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have op : Open_d M w P o :=
    ⟨fun x h => (empty x h).elim,fun x h => (empty x h).elim⟩
  exact heavy ⟨o,op,light Z P (tiny_empty Z hw d empty),
    fun x xc xu => (no ⟨x,xc,xu⟩).elim⟩

theoremₛ positive_complement (hw : M.IsOmega w) (power : pow P w)
    (small : Null_d pairs w P X) :
    ∃ U, Open_d M w P U ∧ M.MemberSubset X U ∧ Rich_d pairs w P U P := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨k,t,hk⟩ := hw.1.2 o ho
  obtain_dep ⟨d,r,hd⟩ := hw.1.2 k hk
  obtain_dep ⟨U,op,l,sub⟩ := small.2 d hd
  refine ⟨U,op,sub,d,hd,?_⟩
  rintro ⟨V,v,vl,cover⟩
  apply full_large Z hw power t.predecessor_mem
  have bound : Light_d pairs w P k P := light_pair Z hw power hd r.predecessor_mem op v l vl
    (fun x hx => (Classical.em (M.mem x U)).imp id (cover x hx))
  exact bound P (full hw P) (fun _ h => h)

theoremₛ cell_family (I C E k : M.Domain) :
    ∃ R, card R I ∧ ∀ A, M.mem A R ↔ ∃ j, M.mem j I ∧ Cell_d M C E k j A := by
  obtainₛ Q,q := ⟪𝒫(C)⟫
  obtainₛ f,fn,read := ⟪j ∈ I ↦ A ∈ Q | cell_sat_l(C,E,k,j,A)⟫ using pairs
  case total => exact fun j _ => cell Z C E k j
  case unique => exact fun _ _ A B a b => Z.1.eq_of_same_members _ _ fun x => (a x).trans (b x).symm
  case bound => exact fun _ A _ a => (q A).mpr (fun x hx => ((a x).mp hx).1)
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  refine ⟨R,ZFC.surjection_bound_l pairs Z ⟨fn.1,fn.2.1,?_⟩ ?_,?_⟩
  · intro j hj
    obtain_dep ⟨A,_,ja⟩ := fn.2.2 j hj
    exact ⟨A,(ran A).mpr ⟨j,ja⟩,ja⟩
  · intro A ha
    obtain_dep ⟨j,ja⟩ := (ran A).mp ha
    exact ⟨j,fn.input_mem_of_pairMember ja,ja⟩
  intro A
  refine (ran A).trans ⟨?_,?_⟩
  · rintro ⟨j,ja⟩
    exact ⟨j,(read j A).mp ja⟩
  rintro ⟨j,h⟩
  exact ⟨j,(read j A).mpr h⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
