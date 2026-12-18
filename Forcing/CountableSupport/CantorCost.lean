import CantorBlocks

/-! A clopen has cost at most 1/|D| if |D| copies fit into each sufficiently high binary level. -/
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

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Cost_d / cost_m (w D X) in M using J :=
  ⟪∃ n ∈ w, ∀ m ∈ w, n ⊆ m → ∀ U A, Formula.satisfies_isPowerSet_iff(U,m) →
    words_sat_l(m,X,A) → upper_sat_l(D,A,U)⟫

theoremₛ commute (bc : prod X B C) (abc : prod Y A X)
    (ac : prod U A C) (bac : prod V B U) : card Y V := by
  obtainₛ J,ab := ⟪A × B⟫ using pairs
  obtainₛ K,ba := ⟪B × A⟫ using pairs
  obtainₛ L,jc := ⟪J × C⟫ using pairs
  obtainₛ W,kc := ⟪K × C⟫ using pairs
  exact trans Z (unassoc Z ab jc bc abc)
    (trans Z (product Z jc kc (swap Z ab ba) (refl Z C)) (assoc Z ba kc ac bac))

theorem cube (power : pow P w) (nw : M.MemberSubset n w) (u : pow U n) :
    Words_d M n P U := by
  intro x
  exact (u x).trans ⟨fun h => ⟨(power x).mpr (fun i hi => nw i (h i hi)),h⟩,And.right⟩

/-- A single finite calculation suffices at a deciding level. The
same injection bound holds at all higher levels. -/
theoremₛ start (hw : M.IsOmega w) (power : pow P w)
    (hn : M.mem n w) (dec : Decided_d M P X n)
    (u : pow U n) (a : Words_d M n X A) (h : Upper_d pairs D A U) :
    Cost_d pairs w D X := by
  refine ⟨n,hn,?_⟩
  intro m hm nm V B v b
  obtainₛ G,gap := ⟪i ∈ m | i ∉ n⟫
  obtainₛ S,slots := ⟪𝒫(G)⟫
  obtainₛ J,sa := ⟪S × A⟫ using pairs
  obtainₛ K,su := ⟪S × U⟫ using pairs
  have mw := (hw.isOrdinal kp).transitive.memberSubset hm
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  have small := (free_bits Z power mw nm gap dec a b slots sa).2
  have large := (free_bits Z power mw nm gap
    (show Decided_d M P P n from fun _ _ _ e _ => e)
    (cube power nw u) (cube power mw v) slots su).1
  obtain_dep ⟨E,da,le⟩ := h
  obtainₛ F,se := ⟪S × E⟫ using pairs
  obtainₛ L,dj := ⟪D × J⟫ using pairs
  obtainₛ W,db := ⟪D × B⟫ using pairs
  exact ⟨W,db,trans Z (product Z db dj (refl Z D) small)
    (trans Z (commute Z sa dj da se)
      (trans Z (product Z se su (refl Z S) le) large))⟩

theoremₛ large_words (hw : M.IsOmega w) (power : pow P w)
    (hn : M.mem n w) (dec : Decided_d M P X n)
    (u : pow U n) (a : Words_d M n X A) (h : ¬ Cost_d pairs w D X) :
    Lower_d pairs D A U := by
  obtainₛ W,da := ⟪D × A⟫ using pairs
  exact ⟨W,da,(total Z W U).resolve_left fun le => h (start Z hw power hn dec u a ⟨W,da,le⟩)⟩

theoremₛ reduce (h : Cost_d pairs w D X) (ed : card E D) (sub : M.MemberSubset Y X) :
    Cost_d pairs w E Y := by
  obtain_dep ⟨n,hn,after⟩ := h
  refine ⟨n,hn,?_⟩
  intro m hm nm U A u a
  obtain_dep ⟨B,b⟩ := words Z m X
  refine weaker Z (after m hm nm U B u b) ed (inc Z ?_)
  intro x hx
  obtain ⟨xy,xm⟩ := (a x).mp hx
  exact (b x).mpr ⟨sub x xy,xm⟩

theoremₛ zero (hw : M.IsOmega w) (D : M.Domain) (empty : ∀ x, ¬ M.mem x X) :
    Cost_d pairs w D X := by
  obtain_dep ⟨e,_,he⟩ := hw.1.1
  refine ⟨e,he,?_⟩
  intro m _ _ U A _ a
  obtainₛ W,da := ⟪D × A⟫ using pairs
  refine ⟨W,da,inc Z ?_⟩
  intro p hp
  obtain_dep ⟨_,_,x,hx,_⟩ := (da p).mp hp
  exact (empty x ((a x).mp hx).1).elim

end CantorMass
end InfinitaryCombinatorics.CountableSupport
