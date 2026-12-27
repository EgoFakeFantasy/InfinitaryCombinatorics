import MorassTwoMarkedPath

/-! # Labelling the legs by path ranks

The converse uses the order type of the carried paths. Its graph supplies
a single set of labels for all the marked stages, without a choice of representatives.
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

set_predicate RankGuide_d / morassTwoRankGuide_m (D θ S R T G) in M :=
  ⟪∀ i z x, Cell_d(G,i,z,x) ↔ ∃ p, Rider_d(D,θ,S,R,i,p) ∧
    rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(p,z,T)⟫

theoremₛ rank_guide (num : Numbered Z D θ P T α) (S R : M.Domain) :
    ∃ G, RankGuide_d D θ S R T G := by
  let I := pairs Z
  obtain ⟨W,b⟩ := path_bound Z D
  obtainₛ Q, pair := ⟪α × W⟫ using I
  obtainₛ L, both := ⟪S ∪ Q⟫
  obtainₛ G, _rel, read := ⟪i, t ∈ L | ∃ z x p, kpair_sat_l(t,z,x) ∧
    Rider_d(D,θ,S,R,i,p) ∧ rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(p,z,T)⟫ using I
  refine ⟨G,?_⟩
  intro i z x
  constructor
  · rintro ⟨_,r,e⟩
    obtain ⟨_,_,_,_,p,d,h⟩ := (read _ _).mp r
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e d
    exact ⟨p,h⟩
  rintro ⟨p,s,ix,pz⟩
  obtain ⟨_,e⟩ := I.total z x
  have t := (pair _).mpr ⟨z,num.level pz,x,b _ _ (s.1.point ix),e⟩
  exact ⟨_,(read _ _).mpr ⟨(both _).mpr (.inl s.2.1),(both _).mpr (.inr t),z,x,p,e,s,ix,pz⟩,e⟩

theoremₛ RankGuide_d.guide (rank : RankGuide_d D θ S R T G) (ctx : Transport Z D θ S R)
    (num : Numbered Z D θ P T α) (c : Carriers_d D θ S R P) : OrderGuide_d D S R α G := by
  refine ⟨num.wo,?_,?_,?_,?_⟩
  · intro i _ z x e
    obtain ⟨_,r,ix,pz⟩ := (rank _ _ _).mp e
    exact ⟨num.level pz,r.1.point ix⟩
  · intro i _ z x l y e d
    obtain ⟨_,r,ix,pz⟩ := (rank _ _ _).mp e
    obtain ⟨_,s,iy,ql⟩ := (rank _ _ _).mp d
    exact (num.order pz ql).symm.trans (r.strict_iff ctx s ix iy)
  · intro i a j b f m z x y e xy
    obtain ⟨p,r,ix,pz⟩ := (rank _ _ _).mp e
    obtain ⟨_,jy⟩ := r.1.get (ctx.sub _ b)
    have u := ctx.leg a b m
    obtain rfl := ctx.value (ctx.sub _ b) u (r.2.2 _ b _ _ _ m ix jy) xy
    exact (rank _ _ _).mpr ⟨p,r.later ctx b u.1,jy,pz⟩
  rintro i a j b f m x ⟨_,xy,_⟩
  obtain ⟨p,r,ix⟩ := ctx.carried a (ctx.bounds (ctx.sub _ b) (ctx.leg a b m) xy).1
  obtain ⟨_,pz⟩ := num.image ((c p).mpr ⟨i,r⟩)
  exact ⟨_,(rank _ _ _).mpr ⟨p,r,ix,pz⟩⟩

theoremₛ Transport.guide_iff (ctx : Transport Z D θ S R) :
    (∃ α G, OrderGuide_d D S R α G) ↔ GapRiderMin_d D θ S R := by
  refine ⟨fun ⟨_,_,u⟩ => u.minimum ctx,fun h => ?_⟩
  obtain ⟨P,c⟩ := carriers_ex Z D θ S R
  obtain ⟨_,_,num⟩ := (ctx.line_of_minimum (ctx.gap_minimum h) c).enumerate
  obtain ⟨_,r⟩ := rank_guide num S R
  exact ⟨_,_,r.guide ctx num c⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
