import MorassTwoRungHistory

/-! # All horizontal maps at a limit in one internal table

The domain is the actual horizontal fibre. Each entry records every
site from which the corresponding arrow is visible. Distinct arrows
cannot have a common representative, even at one site.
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

set_predicate RungBook_d / morassTwoRungBook_m (F V P Λ k y w R) in M :=
  ⟪(∃ X Y, fn0_sat_l(X,Y,R) ∧ ∀ r, r ∈ X ↔ Leg_d(F,y,w,r)) ∧
    (∀ r Q, rd_entry0_sat_l(r,Q,R) ↔ Leg_d(F,y,w,r) ∧ ∃ l, RungTail_d(F,V,P,Λ,k,y,w,r,l,Q)) ∧
    (∀ r s Q T h e, rd_entry0_sat_l(r,Q,R) → rd_entry0_sat_l(s,T,R) →
      rd_entry0_sat_l(h,e,Q) → rd_entry0_sat_l(h,e,T) → Same_d(r,s)) ∧
    ∀ h ∈ Λ, ∀ D U i x f z p e, PairAt_d(P,h,D,U,i,x,f,z,p) →
      Leg_d(F,x,z,e) → ∃ r Q, rd_entry0_sat_l(r,Q,R) ∧ rd_entry0_sat_l(h,e,Q)⟫

theoremₛ RungCone.book (ctx : RungCone Z κ B C P Γ F N V H Λ k y w)
    (yw : M.mem y w) : ∃ R, RungBook_d F V P Λ k y w R := by
  obtain ⟨_,_,ck,wc⟩ := ctx.pt
  have st := ctx.upper.low
  have wn := st.down (ctx.upper.bound _ ctx.kh _ _ ck) wc
  obtain ⟨_,A,cw⟩ := st.cell wn
  obtain ⟨X,fib⟩ := fibre_ex Z A y
  have domain (r) : M.mem r X ↔ Leg_d F y w r :=
    (fib r).trans ⟨fun e => ⟨yw,_,_,cw,e⟩,fun m => st.entry wn cw m⟩
  let I := pairs Z
  obtainₛ Y, _range, R, fn, read := ⟪r ∈ X ↦ Q | ∃ l, RungTail_d(F,V,P,Λ,k,y,w,r,l,Q)⟫ using I
  case total =>
    intro r rx
    obtain ⟨_,_,v⟩ := ctx.history ((domain _).mp rx)
    exact ⟨_,_,v⟩
  case unique =>
    rintro _ _ _ _ ⟨_,a⟩ ⟨_,b⟩
    exact (a.unique Z ctx.ol b).2
  refine ⟨R,⟨X,Y,fn0_of_function_l (ZF.modelsKP Z) fn,domain⟩,
    fun r Q => (read r Q).trans (and_congr (domain r) Iff.rfl),?_,?_⟩
  · intro r s Q T h e rq st' he he'
    obtain ⟨_,_,a⟩ := (read _ _).mp rq
    obtain ⟨_,_,b⟩ := (read _ _).mp st'
    obtain ⟨_,_,_,_,_,_,_,_,p,u⟩ := (a.2.2.1 _ _).mp he
    obtain ⟨_,_,_,_,_,_,_,_,q,v⟩ := (b.2.2.1 _ _).mp he'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := p.eq q ctx.run.seq
    exact u.unique ctx.upper ctx.kh v
  intro h hl D U i x f z p e site leg
  obtain ⟨_,m⟩ := ctx.tip _ _ _ _ _ _ _ _ hl site
  obtain ⟨r,u⟩ := m.carry ctx.upper ctx.kh leg
  obtain ⟨l,Q,a⟩ := ctx.history u.2.1
  exact ⟨r,Q,(read _ _).mpr ⟨(domain r).mpr u.2.1,l,a⟩,
    (a.2.2.1 _ _).mpr ⟨hl,_,_,_,_,_,_,_,site,u⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
