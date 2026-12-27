import MorassTwoTrackTowers

/-! # Bounding the length of an unfinished run

Index each active stage by its least outstanding label. A later state
already realizes that label, so these indices form an injection into X.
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

set_predicate FirstRequest_d / morassTwoFirstRequest_m (P X k q) in M :=
  ⟪∃ E T b t, TrackAt_d(P,k,E,T,b,t) ∧ NextGap_d(X,t,q)⟫

namespace EntranceRun
variable (ctx : EntranceRun Z κ D U j a i X s P H)
include ctx

theoremₛ distinct (jk : Le_d j k) (kl : M.mem k l) (lh : M.mem l H)
    (p : FirstRequest_d P X k q) (r : FirstRequest_d P X l q) : False := by
  obtain ⟨_,_,_,_,u,x⟩ := p
  obtain ⟨_,_,_,_,v,y⟩ := r
  obtain ⟨_,m⟩ := (((ctx.rule lh v).2.2.2 _ kl _ _ _ _ u).2 jk).2
  exact y.1.2 ((growingMap_iff.mp m).gain.2 _ x)

theoremₛ active_bound (o : M.IsOrdinal w) (sub : M.MemberSubset X w)
    (active : ∀ k, M.mem k K ↔ M.mem k H ∧ Le_d j k) :
    M.CardinalLessOrEqual (pairs Z) K X := by
  let I := pairs Z
  obtainₛ (point) F, fn, read := ⟪k ∈ K ↦ q ∈ X | FirstRequest_d(P,X,k,q)⟫ using I
  case value =>
    intro k m
    obtain ⟨kh,jk⟩ := (active _).mp m
    obtain ⟨_,_,_,_,p,v⟩ := ctx.state _ kh
    obtain ⟨_,_,_,_,_,more⟩ := v.2.2.1 jk
    obtain ⟨q,x⟩ := next_gap Z more
    refine ⟨q,x.1.1,⟨_,_,_,_,p,x⟩,?_⟩
    rintro y ⟨_,_,_,_,r,u⟩
    obtain ⟨_,_,_,rfl⟩ := p.eq r ctx.seq
    exact x.unique u Z o (sub _ x.1.1) (sub _ u.1.1)
  refine ⟨F,fn,?_⟩
  intro k l q kq lq
  obtain ⟨m,x⟩ := (read _ _).mp kq
  obtain ⟨n,y⟩ := (read _ _).mp lq
  obtain ⟨kh,jk⟩ := (active _).mp m
  obtain ⟨lh,jl⟩ := (active _).mp n
  rcases ctx.seq.1.compare_eq_l Z.1 kh lh with e|h|h
  · exact e
  · exact (ctx.distinct jk h lh x y).elim
  exact (ctx.distinct jl h kh y x).elim

end EntranceRun

end InfinitaryCombinatorics.Jensen.MorassTwo
