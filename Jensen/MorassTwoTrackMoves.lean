import MorassTwoTrackMarkers

/-! # Cofinality on the two diagrams

After discarding the constant initial part, endpoints are cofinal in the
horizontal limit and the bottom moves are cofinal in the vertical limit.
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

theoremₛ Through_d.rooted (q : Through_d j U T) (root : Rooted_d U H)
    (Z : M.Models ZF) (oh : M.IsOrdinal H) (jh : M.mem j H) (ol : M.IsOrdinal L) :
    Rooted_d T L := by
  intro k kl b B c zero
  have kj := Le_d.of_sub Z (ol.mem kl) (oh.mem jh) (fun _ m => (zero _ m).elim)
  exact root _ (kj.inside oh jh) _ _ ((q k kj _ _).mp c) zero

namespace TrackLimit
variable (ctx : TrackLimit Z κ D U j a i X s P H F V θ)
include ctx

theoremₛ high (xt : M.mem x θ) : ∃ k, M.mem k H ∧ Le_d j k ∧
    ∃ E T b t, TrackAt_d P k E T b t ∧ M.mem x b := by
  obtain ⟨_,lh,_,_,r,xl⟩ := ctx.cof.2 _ xt
  obtain ⟨_,kh,jk,lk⟩ := ctx.later lh
  obtain ⟨_,_,_,_,p,_⟩ := ctx.state _ kh
  obtain ⟨_,u⟩ := ctx.cell kh jk p
  have lt := (ctx.spans _ kh _ lk _ _ _ _ r u).1
  exact ⟨_,kh,jk,_,_,_,_,p,(ctx.low.ord.mem (ctx.cof.1 _ kh _ _ u)).transitive _ lt _ xl⟩

theoremₛ chain (read : TrackRows_d P H j Q) : ProgressChain Z F θ i X Q := by
  refine ⟨ctx.low,ctx.labels,?_,?_,?_,?_⟩
  · intro x xt
    obtain ⟨_,kh,jk,_,_,_,_,p,e⟩ := ctx.high xt
    exact ⟨_,_,e,(read _ _).mpr ⟨_,kh,_,_,jk,p⟩⟩
  · intro b t e
    obtain ⟨_,kh,_,_,jk,p⟩ := (read _ _).mp e
    exact ctx.upper_cell kh jk p
  · intro b t v e d
    obtain ⟨_,kh,_,_,jk,p⟩ := (read _ _).mp e
    obtain ⟨_,lh,_,_,jl,q⟩ := (read _ _).mp d
    obtain ⟨_,u⟩ := ctx.cell kh jk p
    obtain ⟨_,r⟩ := ctx.cell lh jl q
    obtain rfl := (ctx.index_le kh lh u r (.inl rfl)).antisymm Z (ctx.seq.1.mem lh)
      (ctx.index_le lh kh r u (.inl rfl))
    exact (p.eq q ctx.seq).2.2.2
  intro _ _ _ _ bc e d
  obtain ⟨_,kh,_,_,jk,p⟩ := (read _ _).mp e
  obtain ⟨_,lh,_,_,jl,q⟩ := (read _ _).mp d
  exact ctx.compare kh lh jk jl p q bc

theoremₛ moves : BottomMoves_d V H := by
  intro l lh
  obtain ⟨k,kh,jk,lk⟩ := ctx.later lh
  obtain ⟨r,orr,rk⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (ctx.seq.1.mem kh)
  obtain ⟨_,nh,kn⟩ := ctx.lim.2.2 _ kh
  have rh := (Le_d.succ_le Z rk orr (ctx.seq.1.mem nh) kn).inside ctx.seq.1 nh
  obtain ⟨_,_,_,_,p,_⟩ := ctx.state _ kh
  obtain ⟨_,_,_,_,q,top,_,_,d⟩ := ctx.state _ rh
  have m := ((d _ rk.predecessor_mem _ _ _ _ p).2 jk).1 rk
  obtain ⟨_,_,_,t,_⟩ := top
  have e := t.2.2.2.2.2.1
  exact ⟨k,kh,lk,r,rh,m.copy ((ctx.kept rh q).copies t).2
    ((Le_d.pred Z e).mpr (.inr rk.predecessor_mem)) e.predecessor_mem⟩

end TrackLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
