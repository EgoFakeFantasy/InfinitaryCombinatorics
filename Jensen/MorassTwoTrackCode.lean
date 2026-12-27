import MorassTwoGrowingLaw

/-! # Recording towers together with their entrances

A state records the original pair of tables, a horizontal endpoint and
an entrance to that endpoint. Neither table needs any extra entries.
The record can be read through restrictions of the history.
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

set_predicate TrackCode_d / morassTwoTrackCode_m (z D U a s) in M :=
  ⟪∃ x y, kpair_sat_l(z,x,y) ∧ kpair_sat_l(x,D,U) ∧ kpair_sat_l(y,a,s)⟫

set_predicate TrackAt_d / morassTwoTrackAt_m (P j D U a s) in M :=
  ⟪∃ z, rd_entry0_sat_l(j,z,P) ∧ TrackCode_d(z,D,U,a,s)⟫

theoremₛ track_code (Z : M.Models ZF) (D U a s : M.Domain) :
    ∃ z, TrackCode_d z D U a s := by
  obtain ⟨x,p⟩ := (pairs Z).total D U
  obtain ⟨y,q⟩ := (pairs Z).total a s
  obtain ⟨z,r⟩ := (pairs Z).total x y
  exact ⟨z,x,y,r,p,q⟩

theoremₛ TrackCode_d.eq (u : TrackCode_d z D U a s) (v : TrackCode_d z E T b t) :
    D = E ∧ U = T ∧ a = b ∧ s = t := by
  obtain ⟨_,_,r,p,q⟩ := u
  obtain ⟨_,_,w,k,l⟩ := v
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M r w
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p k
  exact ⟨rfl,rfl,kpair_injective_l M q l⟩

theoremₛ TrackAt_d.eq (u : TrackAt_d P k D U a s) (v : TrackAt_d P k E T b t)
    (seq : M.IsSequenceOfLength (pairs Z) P H) :
    D = E ∧ U = T ∧ a = b ∧ s = t := by
  obtain ⟨_,p,r⟩ := u
  obtain ⟨_,q,w⟩ := v
  obtain rfl := seq.2.1.2 _ _ _ p q
  exact r.eq w

theoremₛ TrackAt_d.restrict (u : TrackAt_d P k D U a s)
    (r : M.IsRestrictionOf (pairs Z) R P H) (kh : M.mem k H) : TrackAt_d R k D U a s := by
  obtain ⟨z,p,c⟩ := u
  exact ⟨z,(r.2 _ _).mpr ⟨kh,p⟩,c⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
