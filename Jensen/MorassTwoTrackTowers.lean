import MorassTwoTrackChoice

/-! # Forgetting the entrances

Dropping the auxiliary coordinates gives an ordinary tower chain. This
lets us use the original union and regularity arguments without changing
the tower representation.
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

namespace EntranceRun
variable (ctx : EntranceRun Z κ D U j a i X s P H)
include ctx

theoremₛ towers : ∃ R, TowerChain Z κ R H ∧
    ∀ k E T b t, TrackAt_d P k E T b t → Cell_d R k E T := by
  let I := pairs Z
  obtainₛ Y, _range, R, fn, read := ⟪k ∈ H ↦ z | ∃ E T b t,
    kpair_sat_l(z,E,T) ∧ TrackAt_d(P,k,E,T,b,t)⟫ using I
  case total =>
    intro k kh
    obtain ⟨E,T,b,t,p,_⟩ := ctx.state _ kh
    obtain ⟨_,e⟩ := I.total E T
    exact ⟨_,E,T,b,t,e,p⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,_,_,e,p⟩ ⟨_,_,_,_,d,q⟩
    obtain ⟨rfl,rfl,_,_⟩ := p.eq q ctx.seq
    exact kpair_unique_l M Z.1 e d
  have forward (k E T b t : M.Domain) (p : TrackAt_d P k E T b t) :
      Cell_d R k E T := by
    obtain ⟨_,v⟩ := I.total E T
    have kh : M.mem k H := by
      obtain ⟨_,r,_⟩ := p
      exact (ctx.seq.2.2 k).mpr ⟨_,r⟩
    exact ⟨_,(read _ _).mpr ⟨kh,E,T,b,t,v,p⟩,v⟩
  have back {k E T} (u : Cell_d R k E T) : ∃ b t, TrackAt_d P k E T b t := by
    obtain ⟨_,kz,m⟩ := u
    obtain ⟨_,_,_,_,_,n,p⟩ := (read _ _).mp kz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M m n
    exact ⟨_,_,p⟩
  refine ⟨R,⟨⟨ctx.seq.1,fn.1,fn.2.1⟩,?_,?_⟩,forward⟩
  · intro k kh
    obtain ⟨_,_,_,_,p,m⟩ := ctx.state _ kh
    exact ⟨_,_,forward _ _ _ _ _ p,m.1⟩
  intro _ _ kl lh _ _ _ _ x y
  obtain ⟨_,_,u⟩ := back x
  obtain ⟨_,_,v⟩ := back y
  exact ctx.previous u v (.inr kl) lh

end EntranceRun

end InfinitaryCombinatorics.Jensen.MorassTwo
