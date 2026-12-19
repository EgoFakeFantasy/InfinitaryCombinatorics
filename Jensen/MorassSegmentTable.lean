import MorassComparisonLine

/-! # Collecting the canonical L comparisons into one table

Store all maps on closed segments between marked points. Every
input and output is still marked after restriction. The same collection
includes the maps into the terminal row of size the Hartogs number.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Node_d / nodeMorass_m (κ θ B j y) in M :=
  ⟪(Same_d(j,κ) ∧ y ∈ θ) ∨ rd_entry0_sat_l(j,y,B)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SegmentTable_d / segmentTable_m (ω κ θ B G) in M using I :=
  ⟪∀ i j f, Recorded_d(G,i,j,f) ↔
    (i ∈ j ∧ ∃ x y, rd_entry0_sat_l(i,x,B) ∧ Node_d(κ,θ,B,j,y) ∧ Segment_d(ω,i,x,j,y,f))⟫

structure NodeRows (Z : M.Models ZF) (κ θ B : M.Domain) : Prop where
  ko : M.IsOrdinal κ
  top : M.IsOrdinal θ
  kt : M.mem κ θ
  rows : MarkRows_d κ B

namespace NodeRows
variable (rows : NodeRows Z κ θ B)
include rows

theoremₛ small (m : Rd_entry_d i x B) : M.mem x κ := by
  obtain ⟨d,dk,b⟩ := rows.rows.2 i (rows.rows.1 _ _ m).1
  exact rows.ko.transitive _ dk _ (b _ m)

theoremₛ bound (m : Node_d κ θ B i x) : M.mem i θ ∧ M.mem x θ := by
  rcases m with ⟨rfl,a⟩|a
  · exact ⟨rows.kt,a⟩
  exact ⟨rows.top.transitive _ rows.kt _ (rows.rows.1 _ _ a).1,
    rows.top.transitive _ rows.kt _ (rows.small a)⟩

theoremₛ down (m : Node_d κ θ B i x) (ax : M.mem a x) : Node_d κ θ B i a := by
  rcases m with ⟨rfl,d⟩|d
  · exact .inl ⟨rfl,rows.top.transitive _ d _ ax⟩
  exact .inr ((rows.rows.1 _ _ d).2 _ ax)

theoremₛ table (ω : M.Domain) : ∃ G, SegmentTable_d (pairs Z) ω κ θ B G := by
  let I := pairs Z
  obtainₛ C,cart := ⟪θ × θ⟫ using I
  obtainₛ V,pow := ⟪𝒫(C)⟫
  obtainₛ A,za := ⟪θ × V⟫ using I
  obtainₛ W,zw := ⟪θ × A⟫ using I
  obtainₛ G,read := ⟪r ∈ W | ∃ i j f, Rd_triple_d(r,i,j,f) ∧ i ∈ j ∧
    ∃ x y, rd_entry0_sat_l(i,x,B) ∧ Node_d(κ,θ,B,j,y) ∧ Segment_d(ω,i,x,j,y,f)⟫ using I
  refine ⟨G,?_⟩
  intro i j f
  constructor
  · rintro ⟨r,m,t⟩
    obtain ⟨_,_,_,_,l,a⟩ := (read _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t l
    exact a
  rintro ⟨ij,x,y,b,n,s⟩
  obtain ⟨r,t⟩ := triple_ex Z i j f
  refine ⟨r,(read _).mpr ⟨?_,i,j,f,t,ij,x,y,b,n,s⟩,t⟩
  obtain ⟨z,e,d⟩ := t
  obtain ⟨it,xt⟩ := rows.bound (show Node_d κ θ B i x from .inr b)
  obtain ⟨jt,yt⟩ := rows.bound n
  refine (zw _).mpr ⟨i,it,z,(za _).mpr ⟨j,jt,f,(pow _).mpr ?_,e⟩,d⟩
  obtain ⟨_,_,_,_,sx,sy,p,_⟩ := s
  intro q qf
  obtain ⟨a,m,c,l,k⟩ := p.fn.1 q qf
  refine (cart _).mpr ⟨a,?_,c,?_,k⟩
  · rcases pred_cases Z sx m with rfl|ax
    · exact xt
    exact rows.top.transitive _ xt _ ax
  rcases pred_cases Z sy l with rfl|cy
  · exact yt
  exact rows.top.transitive _ yt _ cy

end NodeRows

end InfinitaryCombinatorics.Jensen.Morass
