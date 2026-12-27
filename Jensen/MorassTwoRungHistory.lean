import MorassTwoRungTail

/-! # The canonical internal history of a terminal horizontal arrow

Separate the indices with a representative and take their least member.
The factorization law makes this an entire final segment. Replacement
then assembles its unique representatives into one internal function.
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

theoremₛ RungCone.history (ctx : RungCone Z κ B C P Γ F N V H Λ k y w)
    (s : Leg_d F y w r) : ∃ l Q, RungTail_d F V P Λ k y w r l Q := by
  obtainₛ X, index := ⟪l ∈ Λ | ∃ e, RungAt_d(F,V,P,Λ,k,y,w,r,l,e)⟫
  obtain ⟨h,e,u⟩ := ctx.origin s
  obtain ⟨l,lx,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨h,(index _).mpr ⟨u.1,e,u⟩⟩
  obtain ⟨ll,d,start⟩ := (index _).mp lx
  have dom (a) : M.mem a X ↔ M.mem a Λ ∧ Le_d l a := by
    constructor
    · intro ax
      have al := ((index _).mp ax).1
      refine ⟨al,?_⟩
      rcases ctx.ol.compare_eq_l Z.1 ll al with eq|p|p
      · exact .inl eq
      · exact .inr p
      exact (least _ ax p).elim
    rintro ⟨al,rfl|la⟩
    · exact lx
    obtain ⟨_,_,_,_,_,_,_,p,_⟩ := start.2
    obtain ⟨_,_,_,_,_,_,_,q,_⟩ := ctx.run.atPair _ (ctx.sub _ al)
    obtain ⟨_,v,_⟩ := ctx.next start p q al la
    exact (index _).mpr ⟨al,_,v⟩
  let I := pairs Z
  obtainₛ Y, _range, Q, fn, read := ⟪a ∈ X ↦ t | RungAt_d(F,V,P,Λ,k,y,w,r,a,t)⟫ using I
  case unique => exact fun _ _ _ _ => ctx.unique
  have entry (a t) : Rd_entry_d a t Q ↔ RungAt_d F V P Λ k y w r a t :=
    (read a t).trans ⟨And.right,fun v => ⟨(index _).mpr ⟨v.1,t,v⟩,v⟩⟩
  refine ⟨l,Q,ll,⟨X,Y,fn0_of_function_l (ZF.modelsKP Z) fn,dom⟩,entry,?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q ab he at'
  have v := (entry _ _).mp at'
  obtain ⟨_,e',step⟩ := ctx.next ((entry _ _).mp he) p q v.1 ab
  exact ctx.unique e' v ▸ step

theoremₛ RungTail_d.index (p : RungTail_d F V P Λ k y w r l Q) (h : M.Domain) :
    (∃ e, Rd_entry_d h e Q) ↔ M.mem h Λ ∧ Le_d l h := by
  obtain ⟨_,_,fn,dom⟩ := p.2.1
  refine Iff.trans ?_ (dom _)
  constructor
  · rintro ⟨_,e⟩
    exact (fn.bound_l e).1
  intro hl
  obtain ⟨_,_,e⟩ := fn.2.1 _ hl
  exact ⟨_,e⟩

theoremₛ RungTail_d.unique (p : RungTail_d F V P Λ k y w r l Q) (Z : M.Models ZF)
    (ol : M.IsOrdinal Λ) (q : RungTail_d F V P Λ k y w r h R) : l = h ∧ Q = R := by
  obtain ⟨_,_,f,_⟩ := p.2.1
  obtain ⟨_,_,g,_⟩ := q.2.1
  have qr := relation_subset Z (fn0_function_l (ZF.modelsKP Z) f).1.1
    (B := R) (fun i e m => (q.2.2.1 i e).mpr ((p.2.2.1 i e).mp m))
  have rq := relation_subset Z (fn0_function_l (ZF.modelsKP Z) g).1.1
    (B := Q) (fun i e m => (p.2.2.1 i e).mpr ((q.2.2.1 i e).mp m))
  have eq := Z.1.eq_of_same_members _ _ fun z => ⟨qr z,rq z⟩
  subst R
  have hl := ((q.index _).mp ((p.index _).mpr ⟨p.1,.inl rfl⟩)).2
  have lh := ((p.index _).mp ((q.index _).mpr ⟨q.1,.inl rfl⟩)).2
  rcases hl with rfl|hl
  · exact ⟨rfl,rfl⟩
  rcases lh with rfl|lh
  · exact ⟨rfl,rfl⟩
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((ol.mem p.1).transitive _ hl _ lh)).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
