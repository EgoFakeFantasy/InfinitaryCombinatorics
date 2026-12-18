import MassSlices

/-! Finite sums of upper and lower bounds on proportions. -/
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

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Upper_d / upper_m (D A U) in M using J :=
  ⟪∃ X, Formula.satisfies_isCartesianProduct_iff(X,D,A) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,U)⟫

set_predicate Lower_d / lower_m (D A U) in M using J :=
  ⟪∃ X, Formula.satisfies_isCartesianProduct_iff(X,D,A) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(U,X)⟫
end

theoremₛ up (h : Upper_d pairs D A U) (da : prod X D A) : card X U := by
  obtain_dep ⟨Y,dy,le⟩ := h
  exact trans Z (product Z da dy (refl Z D) (refl Z A)) le

theoremₛ down (h : Lower_d pairs D A U) (da : prod X D A) : card U X := by
  obtain_dep ⟨Y,dy,le⟩ := h
  exact trans Z le (product Z dy da (refl Z D) (refl Z A))

theoremₛ weaker (h : Upper_d pairs D A U) (ed : card E D) (ba : card B A) :
    Upper_d pairs E B U := by
  obtain_dep ⟨X,dx,le⟩ := h
  obtainₛ Y,ey := ⟪E × B⟫ using pairs
  exact ⟨Y,ey,trans Z (product Z ey dx ed ba) le⟩

/-- A family of I sets of relative size at most 1/(I·D) covers
at most a 1/D fraction. -/
theoremₛ upper_sum (hw : M.IsOmega w) (fi : fin I) (fd : fin D) (fx : fin X)
    (id' : prod J I D) (cover : ∀ x, M.mem x X → ∃ i, M.mem i I ∧ Entry_d M i x H)
    (small : ∀ i, M.mem i I → ∀ A, (∀ x, M.mem x A ↔ M.mem x X ∧ Entry_d M i x H) →
      Upper_d pairs J A U) : Upper_d pairs D X U := by
  obtainₛ W,dx := ⟪D × X⟫ using pairs
  refine ⟨W,dx,?_⟩
  by_cases ne : ∃ i, M.mem i I
  case neg =>
    apply inc Z
    intro v hv
    obtain_dep ⟨_,_,x,hx,_⟩ := (dx v).mp hv
    obtain_dep ⟨i,hi,_⟩ := cover x hx
    exact (ne ⟨i,hi⟩).elim
  obtain_dep ⟨i,hi⟩ := ne
  obtainₛ L,iw := ⟪I × W⟫ using pairs
  obtainₛ V,iu := ⟪I × U⟫ using pairs
  obtainₛ P,jx := ⟪J × X⟫ using pairs
  apply divide Z hw (ZF.finite_product_l pairs zf hw fd fx dx) fi hi iw iu
  apply trans Z (unassoc Z id' jx dx iw)
  obtain_dep ⟨F,read,part⟩ := slices Z jx I H
  obtain_dep ⟨G,_,sep,tag⟩ := tags Z iu
  apply pieces Z (I := I) (H := F) (K := G)
  · intro v hv
    obtain_dep ⟨d,_,x,hx,e⟩ := (jx v).mp hv
    obtain_dep ⟨j,hj,hit⟩ := cover x hx
    exact ⟨j,hj,(read j hj v d x hv e).mpr hit⟩
  · exact fun i j v _ _ _ => sep i j v
  intro j hj A B ha hb
  obtainₛ C,cut := ⟪x ∈ X | entry_sat_l(j,x,H)⟫
  exact trans Z (up Z (small j hj C cut) (part j hj A C ha cut)) (tag j hj B hb).1

/-- A disjoint family of sets, each occupying at least a 1/D
fraction of a nonempty finite space, has size at most D. -/
theoremₛ lower_sum (hw : M.IsOmega w) (fi : fin I) (fu : fin U) (hu : M.mem u U)
    (sep : ∀ i j x, M.mem i I → M.mem j I → M.mem x U →
      Entry_d M i x H → Entry_d M j x H → i = j)
    (big : ∀ i, M.mem i I → ∀ A, (∀ x, M.mem x A ↔ M.mem x U ∧ Entry_d M i x H) →
      Lower_d pairs D A U) : card I D := by
  obtainₛ V,iu := ⟪I × U⟫ using pairs
  obtainₛ W,du := ⟪D × U⟫ using pairs
  apply divide_right Z hw fi fu hu iu du
  obtain_dep ⟨F,seen,_,tag⟩ := tags Z iu
  obtain_dep ⟨G,read,part⟩ := slices Z du I H
  apply pieces Z (I := I) (H := F) (K := G)
  · intro v hv
    obtain_dep ⟨i,hi,x,_,e⟩ := (iu v).mp hv
    exact ⟨i,hi,seen v i x hv e⟩
  · intro i j v hi hj hv iv jv
    obtain_dep ⟨d,_,x,hx,e⟩ := (du v).mp hv
    exact sep i j x hi hj hx ((read i hi v d x hv e).mp iv) ((read j hj v d x hv e).mp jv)
  intro i hi A B ha hb
  obtainₛ C,cut := ⟪x ∈ U | entry_sat_l(i,x,H)⟫
  exact trans Z (tag i hi A ha).2 (down Z (big i hi C cut) (part i hi B C hb cut))

end CantorMass
end InfinitaryCombinatorics.CountableSupport
