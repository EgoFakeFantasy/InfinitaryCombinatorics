import MorassTwoTowerAt
import MorassGather
import MorassHistory

/-! # Chains of pairs of initial diagrams

A stage of the recursion is just an ordered pair of internal
tables. At a limit take unions of their graph entries only up to the
two recorded endpoints. The bound for this separation is the same
one used to assemble ordinary morasses.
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


structure TowerChain (Z : M.Models ZF) (κ R H : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) R H
  state : ∀ j, M.mem j H → ∃ D U, Cell_d R j D U ∧ TowerAt_d (pairs Z) κ D U j
  link : ∀ i j, M.mem i j → M.mem j H → ∀ D U E V, Cell_d R i D U →
    Cell_d R j E V → Keeps_d D U i E V

namespace TowerChain
variable (ctx : TowerChain Z κ R H)
include ctx

theoremₛ same (p : Cell_d R i D U) (q : Cell_d R i E T) : D = E ∧ U = T := by
  obtain ⟨z,e,m⟩ := p
  obtain ⟨_,f,n⟩ := q
  obtain rfl := ctx.seq.2.1.2 _ _ _ e f
  exact kpair_injective_l M m n

theoremₛ at_row (ih : M.mem i H) (c : Cell_d R i D U) : TowerAt_d (pairs Z) κ D U i := by
  obtain ⟨_,_,t,q⟩ := ctx.state _ ih
  obtain ⟨rfl,rfl⟩ := ctx.same t c
  exact q

theoremₛ before (p : Cell_d R i D U) (q : Cell_d R j E T)
    (ij : Le_d i j) (jh : M.mem j H) : Keeps_d D U i E T := by
  rcases ij with rfl|l
  · obtain ⟨rfl,rfl⟩ := ctx.same p q
    exact Keeps_d.ident _ _ _
  exact ctx.link _ _ l jh _ _ _ _ p q

theoremₛ upper (ih : M.mem i H) (jh : M.mem j H) (p : Cell_d R i D U)
    (q : Cell_d R j E T) (xi : Le_d x i) (xj : Le_d x j) :
    Cell_d T x a A ↔ Cell_d U x a A := by
  rcases ctx.seq.1.compare_eq_l Z.1 ih jh with e|l|l
  · exact (ctx.before p q (.inl e) jh).1 _ xi _ _
  · exact (ctx.before p q (.inr l) jh).1 _ xi _ _
  exact ((ctx.before q p (.inr l) ih).1 _ xj _ _).symm

theoremₛ lower (ih : M.mem i H) (jh : M.mem j H) (p : Cell_d R i D U)
    (q : Cell_d R j E T) (ci : Cell_d U i a A) (cj : Cell_d T j b B)
    (xa : Le_d x a) (xb : Le_d x b) : Cell_d E x y Y ↔ Cell_d D x y Y := by
  rcases ctx.seq.1.compare_eq_l Z.1 ih jh with e|l|l
  · exact (ctx.before p q (.inl e) jh).2 _ _ ci _ xa _ _
  · exact (ctx.before p q (.inr l) jh).2 _ _ ci _ xa _ _
  exact ((ctx.before q p (.inr l) ih).2 _ _ cj _ xb _ _).symm

theoremₛ gather : ∃ E T, KeepsPast_d R H E T := by
  obtain ⟨V,sub⟩ := gather_bound Z R
  obtainₛ T, up := ⟪p ∈ V | ∃ j ∈ H, ∃ D U x z, Cell_d(R,j,D,U) ∧
    kpair_sat_l(p,x,z) ∧ Le_d(x,j) ∧ p ∈ U⟫
  obtainₛ E, low := ⟪p ∈ V | ∃ j ∈ H, ∃ D U a A x z, Cell_d(R,j,D,U) ∧
    Cell_d(U,j,a,A) ∧ kpair_sat_l(p,x,z) ∧ Le_d(x,a) ∧ p ∈ D⟫
  refine ⟨E,T,?_⟩
  intro i ih D U c
  constructor
  · intro x xi y Y
    constructor
    · rintro ⟨z,⟨p,k,m⟩,t⟩
      obtain ⟨_,j,jh,_,_,_,_,d,q,l,v⟩ := (up _).mp m
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M q k
      exact (ctx.upper ih jh c d xi l).mp ⟨_,⟨_,k,v⟩,t⟩
    rintro ⟨z,⟨p,k,m⟩,t⟩
    exact ⟨z,⟨p,k,(up p).mpr ⟨(sub _ _ _ c).2 _ m,i,ih,D,U,x,z,c,k,xi,m⟩⟩,t⟩
  intro a A b x xa y Y
  constructor
  · rintro ⟨z,⟨p,k,m⟩,t⟩
    obtain ⟨_,j,jh,_,_,_,_,_,_,d,h,q,l,v⟩ := (low _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M q k
    exact (ctx.lower ih jh c d b h xa l).mp ⟨_,⟨_,k,v⟩,t⟩
  rintro ⟨z,⟨p,k,m⟩,t⟩
  exact ⟨z,⟨p,k,(low p).mpr ⟨(sub _ _ _ c).1 _ m,i,ih,D,U,a,A,x,z,c,b,k,xa,m⟩⟩,t⟩

end TowerChain

end InfinitaryCombinatorics.Jensen.MorassTwo
