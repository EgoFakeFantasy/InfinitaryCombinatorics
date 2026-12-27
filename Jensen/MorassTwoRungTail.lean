import MorassTwoRungComposition

/-! # Representatives at all late sites of a cofinal pair

Use arbitrary internal ordinal lengths. A representative belongs to the
given pair at its own site. There is no external sequence of choices and
no continuity assumption on the set of representatives.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate RungAt_d / morassTwoRungAt_m (F V P Λ k y w r l e) in M :=
  ⟪l ∈ Λ ∧ ∃ D U i x f z p, PairAt_d(P,l,D,U,i,x,f,z,p) ∧ Rung_d(F,V,i,x,z,e,k,y,w,r)⟫

set_predicate RungTail_d / morassTwoRungTail_m (F V P Λ k y w r l Q) in M :=
  ⟪l ∈ Λ ∧ (∃ X Y, fn0_sat_l(X,Y,Q) ∧ ∀ h, h ∈ X ↔ h ∈ Λ ∧ Le_d(l,h)) ∧
    (∀ h e, rd_entry0_sat_l(h,e,Q) ↔ RungAt_d(F,V,P,Λ,k,y,w,r,h,e)) ∧
    ∀ h a D U i x f z p E T j c g d q e t, PairAt_d(P,h,D,U,i,x,f,z,p) →
      PairAt_d(P,a,E,T,j,c,g,d,q) → h ∈ a → rd_entry0_sat_l(h,e,Q) →
      rd_entry0_sat_l(a,t,Q) → Rung_d(F,V,i,x,z,e,j,c,d,t)⟫

structure RungCone (Z : M.Models ZF) (κ B C P Γ F N V H Λ k y w : M.Domain) : Prop where
  run : PairRun Z κ B C P Γ
  upper : UpperDiagram Z F N V H
  ol : M.IsOrdinal Λ
  sub : M.MemberSubset Λ Γ
  kh : M.mem k H
  lim : M.IsLimitOrdinal k
  pt : Pt_d V k w
  cofinal : ∀ i, M.mem i k → ∃ l, M.mem l Λ ∧
    ∃ D U j x f z p, PairAt_d P l D U j x f z p ∧ M.mem i j
  tip : ∀ l D U i x f z p, M.mem l Λ → PairAt_d P l D U i x f z p →
    ∃ m, Rail_d V i x z k y w m

namespace RungCone
variable (ctx : RungCone Z κ B C P Γ F N V H Λ k y w)
include ctx

theoremₛ origin (s : Leg_d F y w r) : ∃ l e, RungAt_d F V P Λ k y w r l e := by
  obtain ⟨_,_,_,_,v⟩ := ctx.upper.rung_origin ctx.kh ctx.lim ctx.pt s
  obtain ⟨_,m,_⟩ := v.2.2
  obtain ⟨_,ll,_,_,_,_,_,_,_,p,ij⟩ := ctx.cofinal _ m.1.1
  obtain ⟨_,a⟩ := ctx.tip _ _ _ _ _ _ _ _ ll p
  obtain ⟨_,_,b,_⟩ := v.at_later ctx.upper ctx.kh ij a
  exact ⟨_,_,ll,_,_,_,_,_,_,_,p,b⟩

theoremₛ unique (s : RungAt_d F V P Λ k y w r l e)
    (t : RungAt_d F V P Λ k y w r l d) : e = d := by
  obtain ⟨_,_,_,_,_,_,_,_,a,v⟩ := s
  obtain ⟨_,_,_,_,_,_,_,_,b,u⟩ := t
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := a.eq b ctx.run.seq
  exact v.injective ctx.upper ctx.kh u

theoremₛ next (s : RungAt_d F V P Λ k y w r l e)
    (p₀ : PairAt_d P l D U i x f z p) (q₀ : PairAt_d P h E T j c g d q)
    (hl : M.mem h Λ) (lh : M.mem l h) :
    ∃ t, RungAt_d F V P Λ k y w r h t ∧ Rung_d F V i x z e j c d t := by
  obtain ⟨_,_,_,_,_,_,_,_,a,v⟩ := s
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := p₀.eq a ctx.run.seq
  obtain ⟨_,b⟩ := ctx.tip _ _ _ _ _ _ _ _ hl q₀
  obtain ⟨_,e',u,_⟩ := v.at_later ctx.upper ctx.kh (ctx.run.link p₀ q₀ lh).1 b
  exact ⟨_,⟨hl,_,_,_,_,_,_,_,q₀,u⟩,e'⟩

end RungCone

end InfinitaryCombinatorics.Jensen.MorassTwo
