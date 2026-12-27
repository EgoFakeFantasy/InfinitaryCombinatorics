import MorassTwoMarkTransport

/-! # Comparing paths by their labels

Two labels can enter at different stages. Compare their physical values
after transporting both to one later marked stage.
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

theoremₛ Rider_d.strict_iff (s : Rider_d D θ S R i p) (ctx : Transport Z D θ S R)
    (t : Rider_d D θ S R i q) (ix : Rd_entry_d i x p) (iy : Rd_entry_d i y q) :
    Below_d D p q ↔ M.mem x y := by
  refine ⟨fun b => ?_,fun xy => (s.ray ctx t ix iy xy).below⟩
  rcases (s.up_to ctx t ix iy).mp (.inr b) with e|e
  · obtain rfl := e
    obtain rfl := s.unique ctx t ix iy
    exact (ctx.asymm s.1 s.1 b b).elim
  exact e

theoremₛ OrderGuide_d.compare (guide : OrderGuide_d D S R α G)
    (ctx : Transport Z D θ S R) (a : GuideRank_d D θ S R G p z)
    (b : GuideRank_d D θ S R G q l) : Below_d D p q ↔ M.mem z l := by
  obtain ⟨_,_,r,ix,c⟩ := a
  obtain ⟨_,_,s,jy,d⟩ := b
  obtain ⟨k,ks,ik,jk⟩ := ctx.high (ctx.sub _ r.2.1) (ctx.sub _ s.2.1)
  obtain ⟨_,r',kx,c'⟩ := guide.later ctx r ix c ks ik
  obtain ⟨_,s',ky,d'⟩ := guide.later ctx s jy d ks jk
  exact (r'.strict_iff ctx s' kx ky).trans (guide.2.2.1 _ ks _ _ _ _ c' d').symm

theoremₛ OrderGuide_d.minimum (guide : OrderGuide_d D S R α G)
    (ctx : Transport Z D θ S R) : GapRiderMin_d D θ S R := by
  rintro B all ⟨p,pb⟩
  obtainₛ A, read := ⟪z ∈ α | ∃ q ∈ B, GuideRank_d(D,θ,S,R,G,q,z)⟫
  obtain ⟨_,za,a⟩ := (all _ pb).rank guide
  obtain ⟨_,u,low⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨za,p,pb,a⟩⟩
  obtain ⟨_,q,qb,d⟩ := (read _).mp u
  refine ⟨q,qb,?_⟩
  intro r rb
  rcases (all _ qb).carried.compare ctx (all _ rb).carried with e|e|e
  · exact .inl e
  · exact .inr e
  obtain ⟨_,la,b⟩ := (all _ rb).rank guide
  exact (low _ ((read _).mpr ⟨la,r,rb,b⟩) ((guide.compare ctx b d).mp e)).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
