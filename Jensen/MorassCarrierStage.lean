import MorassStationStage

/-! # Answering a small family on one carrier

Only the seed is shared between the upper hull and the tests on
a lower carrier. The two instruction schedules remain separate.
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
set_predicate CarrierStage_d / carrierStage_m (ω κ U V D R t X i Y) in M using I :=
  ⟪RecoveryStage_d(ω,V,D,R,t,κ,X,i) ∧ SupplyStage_d(ω,U,κ,V,D,R,t,X,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BelowStage_d / belowStageMorass_m (ω A κ η U X i Y) in M using I :=
  ⟪∃ V N D R F, Layer_d(ω,η,V,N) ∧ Level_d(A,V,N,D,R,F) ∧
    CarrierStage_d(ω,κ,U,V,D,R,F,X,i,Y)⟫

theoremₛ sparse_at (g : RegularLevel Z ω U L B W E) (sub : M.MemberSubset s E) :
    SparseBasis Z ω U B W s :=
  ⟨g.toBasis.cut sub,g.sparseBase,g.sparseTop.sub Z sub⟩

theoremₛ CarrierStage_d.mono (h : CarrierStage_d (pairs Z) ω κ U V D R t X i Y)
    (src : Basis Z ω V D R t) (ij : M.MemberSubset i j) (sub : M.MemberSubset Y P) :
    CarrierStage_d (pairs Z) ω κ U V D R t X j P := ⟨h.1.mono src ij,h.2.mono sub⟩

theoremₛ BelowStage_d.mono (h : BelowStage_d (pairs Z) ω A κ η U X i Y)
    (arc : Archive Z ω T A) (ij : M.MemberSubset i j) (sub : M.MemberSubset Y P) :
    BelowStage_d (pairs Z) ω A κ η U X j P := by
  obtain ⟨_,_,_,_,_,v,b,t⟩ := h
  exact ⟨_,_,_,_,_,v,b,t.mono (arc.good b).toBasis ij sub⟩

theoremₛ BelowStage_d.read (h : BelowStage_d (pairs Z) ω A κ η U X i Y)
    (arc : Archive Z ω T A) (v : Layer_d (pairs Z) ω η V N)
    (b : Level_d A V N D R F) : CarrierStage_d (pairs Z) ω κ U V D R F X i Y := by
  obtain ⟨_,_,_,_,_,a,l,m⟩ := h
  obtain ⟨rfl,rfl⟩ := v.unique a
  obtain ⟨_,rfl,rfl,rfl⟩ := arc.hierarchy.unique b l
  exact m

namespace SeedLadder
variable (lad : SeedLadder Z ω κ U B W s p)
include lad

theoremₛ carrier_stage (small : Few_d (pairs Z) κ X)
    (src : SparseBasis Z ω V D R t) (kv : M.MemberSubset κ V) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y →
      CarrierStage_d (pairs Z) ω κ U V D R t X i Y := by
  obtain ⟨a,ak,h⟩ := recover_stage lad.base src.toBasis kv small
  obtain ⟨b,bk,g⟩ := lad.supply_stage small src
  obtain ⟨i,ik,ai,bi⟩ := higher Z lad.base.lim ak bk
  obtain ⟨_,k⟩ := lad.at_seed bk
  have o := lad.base.ord.mem ik
  exact ⟨i,ik,fun _ y => ⟨h.mono src.toBasis (o.transitive _ ai),
    (g _ k).mono (k.seed_mono y (o.transitive _ bi))⟩⟩

theoremₛ below_stage (small : Few_d (pairs Z) κ X)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (bo : M.IsOrdinal β) (bu : M.MemberSubset β U) (hb : M.mem η β) (kh : M.mem κ η) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y →
      BelowStage_d (pairs Z) ω A κ η U X i Y := by
  have o := bo.mem hb
  obtain ⟨V,N,v⟩ := layer_ex Z o (o.transitive _ (o.transitive _ kh _ lad.base.wk))
  obtain ⟨D,R,F,b⟩ := arc.earlier l v (.inr (layer_inside v arc l bu hb))
  have kv := sub_comp (o.transitive _ kh) (v.stage arc.hw).2.2.2.sub
  obtain ⟨i,ik,h⟩ := lad.carrier_stage small (sparse_at (arc.good b) (sub_id _)) kv
  exact ⟨i,ik,fun _ k => ⟨_,_,_,_,_,v,b,h _ k⟩⟩

end SeedLadder

end InfinitaryCombinatorics.Jensen.Morass
