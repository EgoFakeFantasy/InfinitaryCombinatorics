import MorassTwoSharedRank

/-! # One position at a time

A witness for β supplies its own projection, lower diagram, induced
limit and a path. No witness for a different ordinal occurs in the
definition. In particular no choice of a common morass is assumed.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Reachable_d / morassTwoReachable_m (κ θ β) in M using I :=
  ⟪∃ D U V L R E A p, OpenProjection_d(κ,θ,D,U,V,L) ∧
    InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧ Position_d(E,θ,p,β)⟫

set_predicate ReachAtCode_d / morassTwoReachAtCode_m (κ θ J r s t C β) in M using I :=
  ⟪∃ D U V L R E A p, OpenProjection_d(κ,θ,D,U,V,L) ∧
    InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧ Position_d(E,θ,p,β) ∧
    IncidenceCode_d(κ,J,r,s,t,D,U,V,C)⟫

set_predicate UnboundedRanks_d / morassTwoUnboundedRanks_m (κ θ μ) in M using I :=
  ⟪∀ β ∈ μ, ∃ γ, Le_d(β,γ) ∧ Reachable_d(κ,θ,γ)⟫

end

theoremₛ Reachable_d.down (h : Reachable_d (pairs Z) κ θ γ) (m : Le_d β γ) :
    Reachable_d (pairs Z) κ θ β := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,c⟩ := h
  obtain ⟨q,d⟩ := c.down Z m
  exact ⟨_,_,_,_,_,_,_,q,a,b,d⟩

theoremₛ unbounded_iff (Z : M.Models ZF) :
    UnboundedRanks_d (pairs Z) κ θ μ ↔ ∀ β, M.mem β μ → Reachable_d (pairs Z) κ θ β := by
  refine ⟨?_,fun each β m => ⟨β,.inl rfl,each _ m⟩⟩
  intro h β m
  obtain ⟨_,le,k⟩ := h _ m
  exact k.down le

theoremₛ Reachable_d.code (h : Reachable_d (pairs Z) κ θ β)
    (ps : M.IsPowerSetOf P κ) (J r s t : M.Domain) :
    ∃ C, M.mem C P ∧ ReachAtCode_d (pairs Z) κ θ J r s t C β := by
  obtain ⟨D,U,V,L,R,E,A,p,a,b,c⟩ := h
  obtain ⟨C,v⟩ := incidence_code Z κ J r s t D U V
  exact ⟨C,(ps _).mpr (fun _ m => ((v _).mp m).1),D,U,V,L,R,E,A,p,a,b,c,v⟩

theoremₛ ReachAtCode_d.read (k : ReachAtCode_d (pairs Z) κ θ J r s t C β)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) (idx : Tags Z κ J r s t)
    (dst : AtTop Z κ θ D U V L) (inc : IncidenceCode_d κ J r s t D U V C)
    (h : InducedLimit_d D U V κ θ R E A) : ∃ p, Position_d E θ p β := by
  obtain ⟨D',U',V',L',R',E',_,p,src,l,m,v⟩ := k
  have same := idx.match_steps v inc ((openProjection_iff Z).mp src) dst
  exact ⟨p,same.position (R := R') (R' := R) (E := E') ⟨⟨same.src.toLimitProjection,l.1⟩,l.2.1⟩
    ⟨⟨dst.toLimitProjection,h.1⟩,h.2.1⟩ base ht m⟩

theoremₛ PathBook_d.contains (book : PathBook_d E θ P T w)
    (Z : M.Models ZF) (m : Position_d E θ p β) : M.mem β w := by
  obtain ⟨_,_,_,b,r⟩ := m
  have eq := ((b.listing Z).unique Z (book.listing Z)).2
  exact eq ▸ (b.listing Z).mem r

end InfinitaryCombinatorics.Jensen.MorassTwo
