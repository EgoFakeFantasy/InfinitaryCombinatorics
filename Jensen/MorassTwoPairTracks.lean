import MorassTwoPairRun

/-! # Projecting both coordinates without changing the clock

Project the internal ordered pairs onto their two site codes.
The equivalences also rule out any extra site in either projection.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

structure PairTracks (Z : M.Models ZF) (κ B C P Γ R S : M.Domain) : Prop
    extends PairRun Z κ B C P Γ where
  fst : M.IsSequenceOfLength (pairs Z) R Γ
  snd : M.IsSequenceOfLength (pairs Z) S Γ
  left : ∀ l D U i x f, SiteAt_d R l D U i x f ↔ ∃ z p, PairAt_d P l D U i x f z p
  right : ∀ l D U i z p, SiteAt_d S l D U i z p ↔ ∃ x f, PairAt_d P l D U i x f z p

theoremₛ PairRun.tracks (ctx : PairRun Z κ B C P Γ) :
    ∃ R S, PairTracks Z κ B C P Γ R S := by
  let I := pairs Z
  obtainₛ X, _x, R, fn, fst := ⟪l ∈ Γ ↦ r | ∃ a s,
    rd_entry0_sat_l(l,a,P) ∧ kpair_sat_l(a,r,s)⟫ using I
  case total =>
    intro l lg
    obtain ⟨_,_,_,_,_,_,_,⟨_,v,_,_,e,_⟩,_⟩ := ctx.atPair _ lg
    exact ⟨_,_,_,v,e⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,u,e⟩ ⟨_,_,v,d⟩
    obtain rfl := ctx.seq.2.1.2 _ _ _ u v
    exact (kpair_injective_l M e d).1
  obtainₛ Y, _y, S, fun', snd := ⟪l ∈ Γ ↦ s | ∃ a r,
    rd_entry0_sat_l(l,a,P) ∧ kpair_sat_l(a,r,s)⟫ using I
  case total =>
    intro l lg
    obtain ⟨_,_,_,_,_,_,_,⟨_,v,_,_,e,_⟩,_⟩ := ctx.atPair _ lg
    exact ⟨_,_,_,v,e⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,u,e⟩ ⟨_,_,v,d⟩
    obtain rfl := ctx.seq.2.1.2 _ _ _ u v
    exact (kpair_injective_l M e d).2
  refine ⟨R,S,ctx,⟨ctx.seq.1,fn.1,fn.2.1⟩,⟨ctx.seq.1,fun'.1,fun'.2.1⟩,?_,?_⟩
  · intro l D U i x f
    constructor
    · rintro ⟨_,b,c⟩
      obtain ⟨lg,_,_,v,e⟩ := (fst _ _).mp b
      obtain ⟨_,_,_,_,_,_,_,h,_⟩ := ctx.atPair _ lg
      obtain ⟨_,u,_,_,d,k,_⟩ := id h
      obtain rfl := ctx.seq.2.1.2 _ _ _ u v
      obtain ⟨rfl,_⟩ := kpair_injective_l M d e
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k.eq c
      exact ⟨_,_,h⟩
    rintro ⟨_,_,h⟩
    have lg := h.index ctx.seq
    obtain ⟨_,v,_,_,e,k,_⟩ := h
    exact ⟨_,(fst _ _).mpr ⟨lg,_,_,v,e⟩,k⟩
  intro l D U i z p
  constructor
  · rintro ⟨_,b,c⟩
    obtain ⟨lg,_,_,v,e⟩ := (snd _ _).mp b
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := ctx.atPair _ lg
    obtain ⟨_,u,_,_,d,_,k⟩ := id h
    obtain rfl := ctx.seq.2.1.2 _ _ _ u v
    obtain ⟨_,rfl⟩ := kpair_injective_l M d e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k.eq c
    exact ⟨_,_,h⟩
  rintro ⟨_,_,h⟩
  have lg := h.index ctx.seq
  obtain ⟨_,v,_,_,e,_,k⟩ := h
  exact ⟨_,(snd _ _).mpr ⟨lg,_,_,v,e⟩,k⟩

namespace PairTracks
variable (ctx : PairTracks Z κ B C P Γ R S)
include ctx

theoremₛ lower (h : PairAt_d P l D U i x f z p) : SiteAt_d R l D U i x f :=
  (ctx.left _ _ _ _ _ _).mpr ⟨_,_,h⟩

theoremₛ upper (h : PairAt_d P l D U i x f z p) : SiteAt_d S l D U i z p :=
  (ctx.right _ _ _ _ _ _).mpr ⟨_,_,h⟩

end PairTracks

end InfinitaryCombinatorics.Jensen.MorassTwo
