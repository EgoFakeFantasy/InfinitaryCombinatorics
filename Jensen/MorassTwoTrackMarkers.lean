import MorassTwoTrackRows

/-! # Comparisons in the union of old tables

The endpoint in the horizontal diagram determines the corresponding
upper index. In particular, reindexing the entrances by endpoints
keeps both uniqueness and all the comparison maps.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

namespace TrackLimit
variable (ctx : TrackLimit Z κ D U j a i X s P H F V θ)
include ctx

theoremₛ index_le (kh : M.mem k H) (lh : M.mem l H)
    (u : Cell_d V k b B) (r : Cell_d V l c C) (bc : Le_d b c) : Le_d k l := by
  rcases ctx.seq.1.compare_eq_l Z.1 kh lh with e|h|h
  · exact .inl e
  · exact .inr h
  exact (bc.not_lt Z (ctx.low.ord.mem (ctx.cof.1 _ lh _ _ r))
    (ctx.spans _ kh _ h _ _ _ _ r u).1).elim

theoremₛ upper_cell (kh : M.mem k H) (jk : Le_d j k) (p : TrackAt_d P k E T b t) :
    M.mem b θ ∧ Map_d F i b t ∧ Within_d X t ∧ ∃ x, Pending_d X t x := by
  obtain ⟨_,u⟩ := ctx.cell kh jk p
  obtain ⟨top,_,w,_⟩ := ctx.rule kh p
  obtain ⟨⟨_,r⟩,_,_,m,h⟩ := w jk
  obtain ⟨_,_,d,_⟩ := top.top r
  exact ⟨ctx.cof.1 _ kh _ _ u,((ctx.kept kh p).copies d).1.leg d.2.1.predecessor_mem m,h⟩

theoremₛ labels : EntranceLabels_d F i X := by
  have p := ctx.start ctx.jh
  obtain ⟨top,_,w,_⟩ := ctx.rule ctx.jh p
  obtain ⟨⟨_,r⟩,_,lab,m,_⟩ := w (.inl rfl)
  obtain ⟨_,_,d,_⟩ := top.top r
  have sub := ((ctx.kept ctx.jh p).copies d).1
  have l := (Le_d.pred Z d.2.1).mpr (.inr m.1)
  intro x z
  obtain ⟨_,_,c,e⟩ := lab _ z
  exact ⟨_,_,(sub _ l _ _).mpr c,e⟩

theoremₛ compare (kh : M.mem k H) (lh : M.mem l H) (jk : Le_d j k) (jl : Le_d j l)
    (p : TrackAt_d P k E T b t) (q : TrackAt_d P l E' T' c v) (bc : M.mem b c) :
    ∃ f, GrowingMap_d F i X b c t v f := by
  obtain ⟨_,u⟩ := ctx.cell kh jk p
  obtain ⟨_,r⟩ := ctx.cell lh jl q
  rcases ctx.index_le kh lh u r (.inr bc) with rfl|kl
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) c ((ctx.stages.1.eq kh u r).1 ▸ bc)).elim
  obtain ⟨top,_,w,d⟩ := ctx.rule lh q
  obtain ⟨f,h⟩ := ((d _ kl _ _ _ _ p).2 jk).2
  obtain ⟨_,rl⟩ := (w jl).1
  obtain ⟨_,_,z,_⟩ := top.top rl
  have o := KP.successor_isOrdinal (ZF.modelsKP Z)
    (ctx.low.ord.mem (ctx.cof.1 _ lh _ _ r)) z.2.1
  exact ⟨f,growingMap_iff.mpr ((growingMap_iff.mp h).copy ((ctx.kept lh q).copies z).1 o
    z.2.1.predecessor_mem)⟩

end TrackLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
