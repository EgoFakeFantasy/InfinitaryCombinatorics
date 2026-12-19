import MorassHeights

/-! # Appending a row without changing the earlier diagram

The representation only constrains entries on the indicated domain.
First restrict the table to that domain so that unrelated entries at
later indices cannot affect the construction.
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

set_predicate Append_d / appendRow_m (D h E w A) in M :=
  ⟪(∀ i ∈ h, ∀ u B, Cell_d(E,i,u,B) ↔ Cell_d(D,i,u,B)) ∧
    ∀ u B, Cell_d(E,h,u,B) ↔ (Same_d(u,w) ∧ Same_d(B,A))⟫

theoremₛ append_row (Z : M.Models ZF) (D h w A : M.Domain) :
    ∃ E, Append_d D h E w A := by
  let I := pairs Z
  obtain ⟨z,k⟩ := I.total w A
  obtain ⟨t,l⟩ := I.total h z
  obtainₛ B, cut := ⟪p ∈ D | ∃ i ∈ h, ∃ y, kpair_sat_l(p,i,y)⟫
  obtainₛ E, add := ⟪B ∪ {t}⟫
  have irr := KP.mem_irrefl_d (ZF.modelsKP Z) h
  refine ⟨E,?_,?_⟩
  · intro i ih u F
    constructor
    · rintro ⟨y,⟨p,r,m⟩,a⟩
      rcases (add p).mp m with pb|rfl
      · exact ⟨y,⟨p,r,((cut p).mp pb).1⟩,a⟩
      exact (irr ((kpair_injective_l M r l).1 ▸ ih)).elim
    rintro ⟨y,⟨p,r,m⟩,a⟩
    exact ⟨y,⟨p,r,(add _).mpr (.inl ((cut _).mpr ⟨m,i,ih,y,r⟩))⟩,a⟩
  intro u F
  constructor
  · rintro ⟨y,⟨p,r,m⟩,a⟩
    rcases (add p).mp m with pb|rfl
    · obtain ⟨_,_,ih,_,g⟩ := (cut p).mp pb
      exact (irr ((kpair_injective_l M g r).1 ▸ ih)).elim
    obtain rfl := (kpair_injective_l M r l).2
    exact kpair_injective_l M a k
  rintro ⟨rfl,rfl⟩
  exact ⟨z,⟨t,l,(add _).mpr (.inr rfl)⟩,k⟩

theoremₛ Row_d.change (r : Row_d D j w A)
    (same : ∀ i, M.mem i j → ∀ v B, Cell_d E i v B ↔ Cell_d D i v B) :
    Row_d E j w A := by
  refine ⟨r.1,r.2.1,r.2.2.1,?_,?_,?_,?_,r.2.2.2.2.2.2.2⟩
  · exact fun i ij _ _ c _ a => r.map ij ((same i ij _ _).mp c) a
  · exact fun k kj _ _ c _ ik => r.triangle ik kj ((same k kj _ _).mp c)
  · exact fun i ij _ _ c s => r.fork s ((same i ij _ _).mp c)
  intro l i ij f g a b
  obtain ⟨k,kj,ik,_,_,_,_,_,c,m,n,t,p,q⟩ := r.directed l ij a b
  exact ⟨k,kj,ik,_,_,_,_,_,(same k kj _ _).mpr c,m,n,t,p,q⟩

theoremₛ Append_d.last (a : Append_d D h E w A) : Cell_d E h w A :=
  (a.2 _ _).mpr ⟨rfl,rfl⟩

theoremₛ Append_d.stage (a : Append_d D h E w A) (ctx : Stage Z D h)
    (r : Row_d D h w A) (s : M.SuccessorOf l h) : Stage Z E l := by
  refine ⟨KP.successor_isOrdinal (ZF.modelsKP Z) ctx.ord s,⟨?_,?_⟩,?_⟩
  · intro j jl
    rcases pred_cases Z s jl with rfl|jh
    · exact ⟨_,_,a.last⟩
    obtain ⟨_,_,c⟩ := ctx.cell jh
    exact ⟨_,_,(a.1 j jh _ _).mpr c⟩
  · intro j jl u B v C b c
    rcases pred_cases Z s jl with rfl|jh
    · obtain ⟨rfl,rfl⟩ := (a.2 _ _).mp c
      exact (a.2 _ _).mp b
    exact ctx.diag.1.eq jh ((a.1 j jh _ _).mp b) ((a.1 j jh _ _).mp c)
  intro j jl u B b
  rcases pred_cases Z s jl with rfl|jh
  · obtain ⟨rfl,rfl⟩ := (a.2 _ _).mp b
    exact r.change a.1
  exact (ctx.row jh ((a.1 _ jh _ _).mp b)).change fun i ij => a.1 i (ctx.down jh ij)

end InfinitaryCombinatorics.Jensen.Morass
