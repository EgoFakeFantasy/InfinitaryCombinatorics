import MorassTwoTrackMoves

/-! # Preserving every old record at a limit

An extension may finish the prescribed set of gaps. Accordingly the
output still satisfies the upper bound on gaps, but there is no
requirement that a request remain outstanding.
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

structure TrackExtension (Z : M.Models ZF) (κ j i X P H E T b t : M.Domain) : Prop where
  last : ∃ N L, Tower_d (pairs Z) κ E N T L H b
  past : TrackPast_d P j i X H E T b t
  safe : Within_d X t

namespace TrackLimit
variable (ctx : TrackLimit Z κ D U j a i X s P H F V θ)
include ctx

theoremₛ through (kh : M.mem k H) (u : TrackAt_d P k E T b t)
    (low : Copies_d θ F B) (up : Copies_d H V W) : Keeps_d E T k B W := by
  have q := ctx.kept kh u
  refine ⟨fun _ l _ _ => (up _ (l.inside ctx.seq.1 kh) _ _).trans (q.1 _ l _ _),?_⟩
  intro x A c
  have xt := ctx.cof.1 _ kh _ _ ((q.1 _ (.inl rfl) _ _).mpr c)
  exact fun _ l _ _ => (low _ (l.inside ctx.low.ord xt) _ _).trans (q.2 _ _ c _ l _ _)

theoremₛ advance (rows : TrackRows_d P H j Q)
    (front : LowerFront_d κ F θ B J) (grow : GrowingLimit_d B θ i X Q v)
    (end' : FrontCompletion_d (pairs Z) κ F θ V H B J W G V' A) :
    TrackExtension Z κ j i X P H B W θ v := by
  obtain ⟨_,append⟩ := end'.1.1.1
  refine ⟨⟨J,G,end'.1.2.2⟩,?_,grow.2.1⟩
  intro k kh E T b t p
  refine ⟨ctx.through kh p front.2.2.1 append.1,fun jk => ⟨?_,?_⟩⟩
  · intro hk
    obtain ⟨_,rh,kr⟩ := ctx.lim.2.2 _ kh
    exact (((Le_d.pred Z hk).mp rh).not_lt Z (ctx.seq.1.mem kh) kr).elim
  exact grow.2.2.2 _ _ ((rows _ _).mpr ⟨k,kh,E,T,jk,p⟩)

end TrackLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
