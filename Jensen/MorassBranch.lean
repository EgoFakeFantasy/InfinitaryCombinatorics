import MorassPrefixes

/-! # Ordering compatible paths

The predecessors of a single path form a chain. At a fixed row the
closed prefix through any coordinate is represented exactly, and a
larger row restricts to it through every arrow carrying that point.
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

set_predicate Shadow_d / shadow_m (D p q i x) in M :=
  ⟪∃ a, Ray_d(D,p,q,i,x,a) ∨ (Same_d(p,q) ∧ rd_entry0_sat_l(i,x,p))⟫

set_predicate UnderPath_d / underPath_m (D p q) in M :=
  ⟪Same_d(p,q) ∨ Below_d(D,p,q)⟫

theoremₛ self_shadow (D : M.Domain) (m : Rd_entry_d i x p) :
    Shadow_d D p p i x := ⟨x,.inr ⟨rfl,m⟩⟩

theoremₛ Ray_d.shadow (r : Ray_d D p q i x a) : Shadow_d D p q i x := ⟨a,.inl r⟩

theoremₛ Shadow_d.entry (s : Shadow_d D p q i x) : Rd_entry_d i x p := by
  obtain ⟨_,r|r⟩ := s
  · exact r.1
  exact r.2

theoremₛ Shadow_d.under (s : Shadow_d D p q i x) : UnderPath_d D p q := by
  obtain ⟨_,r|r⟩ := s
  · exact .inr r.below
  exact .inl r.1

theoremₛ Shadow_d.toRay (s : Shadow_d D p q i x) (hq : Path_d D h q)
    (ia : Rd_entry_d i a q) (n : p ≠ q) : Ray_d D p q i x a := by
  obtain ⟨_,r|r⟩ := s
  · exact hq.eq r.2.1 ia ▸ r
  exact (n r.1).elim

structure Limit (Z : M.Models ZF) (D h : M.Domain) : Prop extends Stage Z D h where
  lim : M.IsLimitOrdinal h

namespace Limit
variable (ctx : Limit Z D h)
include ctx

theoremₛ above (ih : M.mem i h) (jh : M.mem j h) :
    ∃ k, M.mem k h ∧ M.mem i k ∧ M.mem j k := higher Z ctx.lim ih jh

theoremₛ trans (hp : Path_d D h p) (hq : Path_d D h q) (ht : Path_d D h t)
    (a : Below_d D p q) (b : Below_d D q t) : Below_d D p t := by
  obtain ⟨i,_,_,r⟩ := a
  obtain ⟨j,_,_,s⟩ := b
  obtain ⟨k,kh,ik,jk⟩ := ctx.above (hp.idx r.1) (hq.idx s.1)
  obtain ⟨_,x⟩ := hp.get kh
  obtain ⟨_,y⟩ := hq.get kh
  obtain ⟨_,z⟩ := ht.get kh
  exact ((r.later ctx.toStage hp hq ik x y).chain
    (s.later ctx.toStage hq ht jk y z) ctx.toStage hq ht).below

theoremₛ asymm (hp : Path_d D h p) (hq : Path_d D h q)
    (a : Below_d D p q) (b : Below_d D q p) : False :=
  hp.ne (ctx.trans hp hq hp a b) Z rfl

theoremₛ compare (hp : Path_d D h p) (hq : Path_d D h q) (ht : Path_d D h t)
    (a : Below_d D p t) (b : Below_d D q t) :
    p = q ∨ Below_d D p q ∨ Below_d D q p := by
  obtain ⟨i,_,_,r⟩ := a
  obtain ⟨j,_,_,s⟩ := b
  obtain ⟨k,kh,ik,jk⟩ := ctx.above (hp.idx r.1) (hq.idx s.1)
  obtain ⟨x,kx⟩ := hp.get kh
  obtain ⟨y,ky⟩ := hq.get kh
  obtain ⟨z,kz⟩ := ht.get kh
  have l := r.later ctx.toStage hp ht ik kx kz
  have m := s.later ctx.toStage hq ht jk ky kz
  obtain ⟨_,_,c,v⟩ := ht.point kz
  rcases ((ctx.row kh c).1.mem v).compare_eq_l Z.1 l.lt m.lt with rfl|u|u
  · exact .inl (l.unique m ctx.toStage ctx.lim hp hq ht)
  · exact .inr (.inl (l.restrict m ctx.toStage hq ht u).below)
  exact .inr (.inr (m.restrict l ctx.toStage hp ht u).below)

theoremₛ shadow_unique (hp : Path_d D h p) (hq : Path_d D h q) (ht : Path_d D h t)
    (r : Shadow_d D p t i x) (s : Shadow_d D q t i x) : p = q := by
  obtain ⟨_,a|⟨rfl,k⟩⟩ := r
  · obtain ⟨_,b|⟨rfl,k⟩⟩ := s
    · obtain rfl := ht.eq a.2.1 b.2.1
      exact a.unique b ctx.toStage ctx.lim hp hq ht
    obtain rfl := hq.eq k a.2.1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ a.lt).elim
  obtain ⟨_,b|⟨rfl,_⟩⟩ := s
  · obtain rfl := hp.eq k b.2.1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ b.lt).elim
  rfl

theoremₛ shadow_order (hp : Path_d D h p) (hq : Path_d D h q) (ht : Path_d D h t)
    (r : Shadow_d D p t i x) (s : Shadow_d D q t i y) (xy : M.mem x y) :
    Ray_d D p q i x y := by
  obtain ⟨_,a|⟨rfl,k⟩⟩ := r
  · obtain ⟨_,b|⟨rfl,k⟩⟩ := s
    · obtain rfl := ht.eq a.2.1 b.2.1
      exact a.restrict b ctx.toStage hq ht xy
    exact hq.eq a.2.1 k ▸ a
  obtain ⟨_,b|⟨rfl,l⟩⟩ := s
  · obtain rfl := hp.eq k b.2.1
    obtain ⟨_,_,c,m⟩ := hp.point k
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (((ctx.row (hp.idx k) c).1.mem m).transitive
      _ b.lt _ xy)).elim
  obtain rfl := hp.eq k l
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ xy).elim

end Limit

end InfinitaryCombinatorics.Jensen.Morass
