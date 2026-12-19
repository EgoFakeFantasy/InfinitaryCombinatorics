import MorassRequestedCuts

/-! # Simultaneous answers in one initial hull

First bound the requests of one finite q and one z. Then bound
the choices of z and finally those of q. At each step the relevant
index set has size strictly below κ.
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

set_predicate BoundAt_d / boundAtMorass_m (U B s β p q z r i) in M :=
  ⟪∃ Y, Hull_d(U,B,s,i,p,p,Y) ∧ ∃ b ∈ β, z ∈ b ∧ b ∈ Y ∧ Fix_d(B,r,β,q,b)⟫

set_predicate BoundsFor_d / boundsForMorass_m (U B W s β p q z i) in M :=
  ⟪∀ r, RequestedCut_d(W,s,r,q) → BoundAt_d(U,B,s,β,p,q,z,r,i)⟫

theoremₛ BoundAt_d.mono (h : BoundAt_d U B s β p q z r i)
    (src : Basis Z ω U B W s) (gen : Generates_d (pairs Z) ω U B s κ p)
    (ko : M.IsOrdinal κ) (jk : M.mem j κ) (ij : M.mem i j) :
    BoundAt_d U B s β p q z r j := by
  obtain ⟨Y,k,b,bb,l,m,g⟩ := h
  have c := gen.2.2.1
  obtain ⟨T,f⟩ := src.hull (sub_comp (ko.transitive _ jk) c.1) c.2.1 c.2.1
  exact ⟨T,f,b,bb,l,k.seed_mono f ((ko.mem jk).transitive _ ij) _ m,g⟩

structure BoundStages (Z : M.Models ZF) (ω κ U B W s β p : M.Domain) : Prop where
  base : Base Z ω κ
  src : SparseBasis Z ω U B W s
  gen : Generates_d (pairs Z) ω U B s κ p
  bounds : ReflectedBounds_d (pairs Z) ω B W s β U

namespace BoundStages
variable (ctx : BoundStages Z ω κ U B W s β p)
include ctx

theoremₛ cuts (fq : Finite_d (pairs Z) ω q) (qu : M.MemberSubset q U)
    (zb : M.mem z β) (zu : M.mem z U) :
    ∃ i, M.mem i κ ∧ BoundsFor_d U B W s β p q z i := by
  let I := pairs Z
  obtain ⟨A,small,cuts⟩ := ctx.src.requests ctx.base fq
  obtainₛ T, un := ⟪A ∪ κ⟫
  obtainₛ R, _rel, read := ⟪r, i ∈ T | BoundAt_d(U,B,s,β,p,q,z,r,i)⟫ using I
  obtain ⟨i,ik,all⟩ := ctx.base.stage_of_table un read small (by
    intro r m
    obtain ⟨b,bb,l,bu,g⟩ := ctx.bounds q fq qu z zb zu r ((cuts _).mp m)
    obtain ⟨j,jk,Y,k,by'⟩ := ctx.src.initial_point ctx.base.lim ctx.gen.2 bu
    exact ⟨j,jk,Y,k,b,bb,l,by',g⟩)
    (fun _ _ _ _ _ jk ij h => h.mono ctx.src.toBasis ctx.gen ctx.base.ord jk ij)
  exact ⟨i,ik,fun r req => all r ((cuts _).mpr req)⟩

theoremₛ points (xu : M.MemberSubset X U) (small : Few_d (pairs Z) κ X)
    (fq : Finite_d (pairs Z) ω q) (qu : M.MemberSubset q U) :
    ∃ i, M.mem i κ ∧ ∀ z, M.mem z X → M.mem z β → BoundsFor_d U B W s β p q z i := by
  let I := pairs Z
  obtainₛ T, un := ⟪X ∪ κ⟫
  obtainₛ R, _rel, read := ⟪z, i ∈ T | z ∈ β → BoundsFor_d(U,B,W,s,β,p,q,z,i)⟫ using I
  apply ctx.base.stage_of_table un read small
  · intro z m
    by_cases zb : M.mem z β
    · obtain ⟨i,ik,d⟩ := ctx.cuts fq qu zb (xu _ m)
      exact ⟨i,ik,fun _ => d⟩
    exact ⟨ω,ctx.base.wk,fun n => (zb n).elim⟩
  intro z _ i _ j jk ij h zb r a
  exact (h zb r a).mono ctx.src.toBasis ctx.gen ctx.base.ord jk ij

theoremₛ parameters (xu : M.MemberSubset X U) (small : Few_d (pairs Z) κ X) :
    ∃ i, M.mem i κ ∧ ∀ q, Finite_d (pairs Z) ω q → M.MemberSubset q X →
      ∀ z, M.mem z X → M.mem z β → BoundsFor_d U B W s β p q z i := by
  let I := pairs Z
  obtain ⟨J,seed,sz⟩ := ctx.base.finite_seeds small
  obtainₛ T, un := ⟪J ∪ κ⟫
  obtainₛ R, _rel, read := ⟪q, i ∈ T | ∀ z ∈ X, z ∈ β → BoundsFor_d(U,B,W,s,β,p,q,z,i)⟫ using I
  obtain ⟨i,ik,h⟩ := ctx.base.stage_of_table un read sz (by
    intro q m
    obtain ⟨qx,fq⟩ := (seed _).mp m
    exact ctx.points xu small fq (sub_comp qx xu)) (by
    intro q _ l _ j jk lj next z zx zb r a
    exact (next z zx zb r a).mono ctx.src.toBasis ctx.gen ctx.base.ord jk lj)
  exact ⟨i,ik,fun q fq qx => h q ((seed _).mpr ⟨qx,fq⟩)⟩

end BoundStages

end InfinitaryCombinatorics.Jensen.Morass
