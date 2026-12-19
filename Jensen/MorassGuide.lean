import MorassPaths

/-! # Extending a cofinal prescription to a path

An earlier value is obtained by pulling one later prescribed value
back along the diagram. A common later prescription makes this
independent of the choice and proves compatibility.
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

set_predicate Lead_d / lead_m (D h A i x) in M :=
  ⟪∃ j ∈ h, ∃ y, rd_entry0_sat_l(j,y,A) ∧ Edge_d(D,i,x,j,y)⟫

structure Guide (Z : M.Models ZF) (D h A : M.Domain) : Prop extends Stage Z D h where
  atLevel : ∀ {i x}, Rd_entry_d i x A → M.mem i h ∧ Pt_d D i x
  cofinal : ∀ i, M.mem i h → ∃ j, M.mem i j ∧ ∃ y, Rd_entry_d j y A
  rise : ∀ {i x j y}, M.mem i j → Rd_entry_d i x A → Rd_entry_d j y A → Edge_d D i x j y

namespace Guide
variable (ctx : Guide Z D h A)
include ctx

theoremₛ lead (ih : M.mem i h) : ∃ x, Lead_d D h A i x := by
  obtain ⟨j,ij,y,m⟩ := ctx.cofinal _ ih
  have a := ctx.atLevel m
  obtain ⟨x,e⟩ := ctx.toStage.reaches a.1 _ ij y a.2
  exact ⟨x,j,a.1,y,m,e⟩

theoremₛ point (a : Lead_d D h A i x) : Pt_d D i x := by
  obtain ⟨_,jh,_,_,e⟩ := a
  exact (ctx.toStage.pts jh e).1

theoremₛ later (a : Lead_d D h A i x) :
    ∃ j, M.mem j h ∧ ∀ k z, M.mem j k → Rd_entry_d k z A → Edge_d D i x k z := by
  obtain ⟨j,jh,y,m,e⟩ := a
  exact ⟨j,jh,fun _ _ jk t => ctx.toStage.join (ctx.atLevel t).1 e (ctx.rise jk m t)⟩

theoremₛ together (a : Lead_d D h A i x) (b : Lead_d D h A j y) :
    ∃ k z, M.mem k h ∧ Edge_d D i x k z ∧ Edge_d D j y k z := by
  obtain ⟨l,lh,c⟩ := ctx.later a
  obtain ⟨m,mh,d⟩ := ctx.later b
  obtain ⟨n,nh,ln,mn⟩ := max_ex Z ctx.ord lh mh
  obtain ⟨k,nk,z,r⟩ := ctx.cofinal _ nh
  have kh := (ctx.atLevel r).1
  have ko := ctx.ord.mem kh
  exact ⟨k,z,kh,c _ _ (sub_lt Z (ctx.ord.mem lh) ln nk ko) r,
    d _ _ (sub_lt Z (ctx.ord.mem mh) mn nk ko) r⟩

theoremₛ path : ∃ p, Path_d D h p ∧ ∀ i x, Rd_entry_d i x A → Rd_entry_d i x p := by
  let I := pairs Z
  obtain ⟨W,bb⟩ := path_bound Z D
  obtainₛ p, fn, read := ⟪i ∈ h ↦ x ∈ W | Lead_d(D,h,A,i,x)⟫ using I
  case total => exact fun _ ih => ctx.lead ih
  case unique =>
    intro _ _ _ _ a b
    obtain ⟨_,_,kh,c,d⟩ := ctx.together a b
    exact ctx.toStage.uniq kh c d
  case bound => exact fun _ _ _ a => bb _ _ (ctx.point a)
  refine ⟨p,⟨⟨W,fn0_of_function_l (ZF.modelsKP Z) fn⟩,?_,?_⟩,?_⟩
  · exact fun i x m => ctx.point ((read i x).mp m).2
  · intro i j x y ij m n
    obtain ⟨_,_,kh,c,d⟩ := ctx.together ((read _ _).mp m).2 ((read _ _).mp n).2
    exact ctx.toStage.branch kh ij c d
  intro i x m
  have ih := (ctx.atLevel m).1
  obtain ⟨j,ij,y,t⟩ := ctx.cofinal _ ih
  exact (read _ _).mpr ⟨ih,j,(ctx.atLevel t).1,y,t,ctx.rise ij m t⟩

end Guide

end InfinitaryCombinatorics.Jensen.Morass
