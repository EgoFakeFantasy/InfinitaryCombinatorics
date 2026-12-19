import MorassBlockLimit
import MorassRecursion

/-! # Reading a limit diagram along the diagonal

Use the i-th state for both its physical row i and its locations
with source i. Thus no entries outside a state's intended length
can enter the limit.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Diagonal_d / diagonalMorass_m (R D S h) in M :=
  ⟪∀ i ∈ h, ∀ E T, Cell_d(R,i,E,T) →
    (∀ u A, Cell_d(D,i,u,A) ↔ Cell_d(E,i,u,A)) ∧
    ∀ x k a, Located_d(S,i,x,k,a) ↔ Located_d(T,i,x,k,a)⟫

theoremₛ gather_bound (Z : M.Models ZF) (R : M.Domain) :
    ∃ U, ∀ i D S, Cell_d R i D S → M.MemberSubset D U ∧ M.MemberSubset S U := by
  obtainₛ A, a := ⟪⋃R⟫
  obtainₛ B, b := ⟪⋃A⟫
  obtainₛ C, c := ⟪⋃B⟫
  obtainₛ V, v := ⟪⋃C⟫
  obtainₛ U, u := ⟪⋃V⟫
  refine ⟨U,?_⟩
  rintro i D S ⟨z,p,t⟩
  have src (X) (eq : X = D ∨ X = S) : M.MemberSubset X U := by
    obtain ⟨w,wz,xw⟩ := (kpair_union_l M t X).mpr eq
    have xv := (v X).mpr ⟨w,(c w).mpr ⟨z,(rd_entry_bound_l a b p).2,wz⟩,xw⟩
    exact fun _ tx => (u _).mpr ⟨X,xv,tx⟩
  exact ⟨src _ (.inl rfl),src _ (.inr rfl)⟩

theoremₛ gather (Z : M.Models ZF) (fn : M.IsSetFunction (pairs Z) R) (h : M.Domain) :
    ∃ D S, Diagonal_d R D S h := by
  obtain ⟨U,sub⟩ := gather_bound Z R
  obtainₛ D,rd := ⟪p ∈ U | ∃ i ∈ h, ∃ z E T, kpair_sat_l(p,i,z) ∧ Cell_d(R,i,E,T) ∧ p ∈ E⟫
  obtainₛ S,rs := ⟪p ∈ U | ∃ i ∈ h, ∃ k H E T, Rd_triple_d(p,i,k,H) ∧ Cell_d(R,i,E,T) ∧ p ∈ T⟫
  have same {i E T F V} (d : Cell_d R i E T) (e : Cell_d R i F V) : E = F ∧ T = V := by
    obtain ⟨y,iy,t⟩ := d
    obtain ⟨z,iz,u⟩ := e
    obtain rfl := fn.2 _ _ _ iy iz
    exact kpair_injective_l M t u
  refine ⟨D,S,?_⟩
  intro i ih E T c
  constructor
  · intro w A
    constructor
    · rintro ⟨z,⟨p,k,m⟩,t⟩
      obtain ⟨_,_,_,_,_,_,l,d,u⟩ := (rd _).mp m
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
      obtain ⟨rfl,rfl⟩ := same c d
      exact ⟨_,⟨p,k,u⟩,t⟩
    rintro ⟨z,⟨p,k,m⟩,t⟩
    exact ⟨z,⟨p,k,(rd _).mpr ⟨(sub _ _ _ c).1 _ m,i,ih,z,E,T,k,c,m⟩⟩,t⟩
  intro x k a
  constructor
  · rintro ⟨H,⟨p,m,t⟩,xa⟩
    obtain ⟨_,_,_,_,_,_,_,l,d,u⟩ := (rs _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t l
    obtain ⟨rfl,rfl⟩ := same c d
    exact ⟨_,⟨p,u,t⟩,xa⟩
  rintro ⟨H,⟨p,m,t⟩,xa⟩
  exact ⟨H,⟨p,(rs _).mpr ⟨(sub _ _ _ c).2 _ m,i,ih,k,H,E,T,t,c,m⟩,t⟩,xa⟩

end InfinitaryCombinatorics.Jensen.Morass
