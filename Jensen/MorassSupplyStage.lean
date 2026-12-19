import MorassSeedLadder

/-! # Simultaneous bounds and collapse witnesses

All active cuts at a small set are handled together. The upper
hull and the hulls tested at an earlier carrier may differ.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SupplyStage_d / supplyStage_m (ω U κ V D R t X Y) in M using I :=
  ⟪∀ q, Finite_d(ω,q) → Incl_d(q,X) → ∀ r, ActivePred_d(R,t,X,r) →
    ∀ H, Hull_d(V,D,r,κ,q,q,H) → Supplies_d(U,X,H,q,Y)⟫

theoremₛ SupplyStage_d.mono (h : SupplyStage_d (pairs Z) ω U κ V D R t X Y)
    (sub : M.MemberSubset Y P) : SupplyStage_d (pairs Z) ω U κ V D R t X P :=
  fun _ a b _ c _ d => (h _ a b _ c _ d).mono sub

namespace SeedLadder
variable (lad : SeedLadder Z ω κ U B W s p)
include lad

theoremₛ active_stage (small : Few_d (pairs Z) κ X) (src : SparseBasis Z ω V D R t)
    (fq : Finite_d (pairs Z) ω q) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y → ∀ r, ActivePred_d R t X r →
      ∀ H, Hull_d V D r κ q q H → Supplies_d U X H q Y := by
  let I := pairs Z
  obtain ⟨J,sz,cut⟩ := src.active_family lad.base small
  obtainₛ T, un := ⟪J ∪ κ⟫
  obtainₛ F, _rel, read := ⟪r, i ∈ T | ∀ Y, Hull_d(U,B,s,i,p,p,Y) →
    ∀ H, Hull_d(V,D,r,κ,q,q,H) → Supplies_d(U,X,H,q,Y)⟫ using I
  obtain ⟨i,ik,all⟩ := lad.base.stage_of_table un read sz (by
    intro r _
    by_cases ex : ∃ H, Hull_d V D r κ q q H
    · obtain ⟨H,h⟩ := ex
      obtain ⟨i,ik,b⟩ := lad.supplies small fq H
      refine ⟨i,ik,?_⟩
      intro Y g K k
      obtain rfl := h.unique Z k
      exact b _ g
    exact ⟨ω,lad.base.wk,fun _ _ _ k => (ex ⟨_,k⟩).elim⟩) (by
    intro r _ i ik j jk ij b Y g H h
    obtain ⟨_,l⟩ := lad.at_seed ik
    exact (b _ l H h).mono (l.seed_mono g ((lad.base.ord.mem jk).transitive _ ij)))
  exact ⟨i,ik,fun Y g r a => all r ((cut _).mpr a) Y g⟩

theoremₛ supply_stage (small : Few_d (pairs Z) κ X) (src : SparseBasis Z ω V D R t) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y → SupplyStage_d (pairs Z) ω U κ V D R t X Y := by
  let I := pairs Z
  obtain ⟨J,seed,sz⟩ := lad.base.finite_seeds small
  obtainₛ T, un := ⟪J ∪ κ⟫
  obtainₛ F, _rel, read := ⟪q, i ∈ T | ∀ Y, Hull_d(U,B,s,i,p,p,Y) →
    ∀ r, ActivePred_d(R,t,X,r) → ∀ H, Hull_d(V,D,r,κ,q,q,H) → Supplies_d(U,X,H,q,Y)⟫ using I
  obtain ⟨i,ik,all⟩ := lad.base.stage_of_table un read sz
    (fun q m => lad.active_stage small src ((seed q).mp m).2) (by
      intro q _ i ik j jk ij b Y g r a H h
      obtain ⟨_,l⟩ := lad.at_seed ik
      exact (b _ l r a H h).mono (l.seed_mono g ((lad.base.ord.mem jk).transitive _ ij)))
  exact ⟨i,ik,fun Y g q f v => all q ((seed q).mpr ⟨v,f⟩) Y g⟩

end SeedLadder

end InfinitaryCombinatorics.Jensen.Morass
