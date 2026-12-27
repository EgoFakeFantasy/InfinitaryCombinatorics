import MorassTwoTrackLimit

/-! # Reindexing active records by their horizontal rows

Form the set of ordered pairs of endpoints and entrance graphs by
replacement on the active tail. The history may have arbitrary length.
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

set_predicate TrackRows_d / morassTwoTrackRows_m (P H j Q) in M :=
  ⟪∀ b t, rd_entry0_sat_l(b,t,Q) ↔
    ∃ k ∈ H, ∃ E T, Le_d(j,k) ∧ TrackAt_d(P,k,E,T,b,t)⟫

theoremₛ EntranceRun.rows (ctx : EntranceRun Z κ D U j a i X s P H) :
    ∃ Q, TrackRows_d P H j Q := by
  let I := pairs Z
  obtainₛ K, active := ⟪k ∈ H | Le_d(j,k)⟫
  obtainₛ Q, range, G, fn, read := ⟪k ∈ K ↦ z | ∃ E T b t,
    kpair_sat_l(z,b,t) ∧ TrackAt_d(P,k,E,T,b,t)⟫ using I
  case total =>
    intro k m
    obtain ⟨E,T,b,t,p,_⟩ := ctx.state _ ((active _).mp m).1
    obtain ⟨_,e⟩ := I.total b t
    exact ⟨_,E,T,b,t,e,p⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,_,_,e,p⟩ ⟨_,_,_,_,d,q⟩
    obtain ⟨_,_,rfl,rfl⟩ := p.eq q ctx.seq
    exact kpair_unique_l M Z.1 e d
  refine ⟨Q,?_⟩
  intro b t
  constructor
  · rintro ⟨z,l,m⟩
    obtain ⟨k,h,_,_,_,_,r,p⟩ := (range z).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l r
    obtain ⟨kh,jk⟩ := (active _).mp h
    exact ⟨k,kh,_,_,jk,p⟩
  rintro ⟨k,kh,E,T,jk,p⟩
  obtain ⟨_,e⟩ := I.total b t
  exact ⟨_,e,(range _).mpr ⟨k,(active _).mpr ⟨kh,jk⟩,E,T,b,t,e,p⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
