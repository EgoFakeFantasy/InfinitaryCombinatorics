import MorassTwoCapProjection

/-! # Counting the lifted arrows

The fibre over i < j is the image of the admissible pairs in
the old fibre times b+1, with b the target width. Count codes
themselves, without taking a quotient by agreement on the source.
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

namespace CapRows
variable (ctx : CapRows Z D N U V H W K)
include ctx

theoremₛ light (base : Base Z ω κ) (jh : M.mem j H)
    (small : ∀ b B, Cell_d V j b B → M.mem b κ) (oldLight : Light_d (pairs Z) κ V j) :
    Light_d (pairs Z) κ U j := by
  let I := pairs Z
  intro b B cj i ij
  have ih := ctx.st.down jh ij
  obtain ⟨a,A,ci⟩ := ctx.st.cell ih
  obtain ⟨C,d⟩ := ctx.old jh cj
  obtain ⟨E,fib,se⟩ := oldLight _ _ d _ ij
  obtain ⟨F,cut⟩ := fibre_ex Z B i
  have reg (m) := (cut m).trans ((ctx.table.2 _ jh _ _ cj).2.2 i m)
  have bk := small _ _ d
  obtain ⟨R,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (base.ord.mem bk)
  obtainₛ P, prod := ⟪E × R⟫ using I
  obtainₛ X, ok := ⟪z ∈ P | ∃ f t, kpair_sat_l(z,f,t) ∧ Cap_d(a,b,f,t)⟫
  obtainₛ (point) G, fn, read := ⟪z ∈ X ↦ m ∈ F |
    ∃ f t, kpair_sat_l(z,f,t) ∧ CapCode_d(W,a,b,f,t,m)⟫ using I
  case value =>
    intro z zx
    obtain ⟨zp,_,_,e,h⟩ := (ok _).mp zx
    obtain ⟨f,fe,t,_,p⟩ := (prod _).mp zp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p e
    have l : Map_d V i j f := ⟨ij,_,_,d,(fib _).mp fe⟩
    obtain ⟨m,mk,r⟩ := ctx.pool.cap_code Z a b f t
    refine ⟨m,(reg m).mpr ⟨mk,a,A,f,t,ci,l,h,r⟩,⟨f,t,p,r⟩,?_⟩
    rintro n ⟨_,_,e',u⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p e'
    exact r.unique Z u
  have onto : M.IsSetSurjectiveOnto I G X F := by
    intro m mf
    obtain ⟨_,_,_,f,t,u,l,h,r⟩ := (reg m).mp mf
    obtain ⟨rfl,_⟩ := ctx.st.diag.1.eq ih ci u
    obtain ⟨z,p⟩ := I.total f t
    have zp := (prod _).mpr ⟨f,(fib _).mpr (ctx.st.entry jh d l),t,
      (Le_d.pred Z s).mpr h.2.1,p⟩
    have zx := (ok _).mpr ⟨zp,_,_,p,h⟩
    exact ⟨_,zx,(read _ _).mpr ⟨zx,_,_,p,r⟩⟩
  have sp := few_pairs base se (few_mem Z (below_limit Z base.lim bk s)) prod
  have sx := sp.sub (B := X) fun _ m => ((ok _).mp m).1
  exact ⟨F,cut,sx.subsize (ZFC.surjection_bound_l I base.choice fn onto)⟩

theoremₛ lights (base : Base Z ω κ) (sub : M.MemberSubset κ H) (low : Low_d κ V)
    (jk : M.mem j κ) : Light_d (pairs Z) κ U j :=
  ctx.light base (sub _ jk) (low _ jk) (ctx.st.diag.light base ctx.st.ord sub low jk)

end CapRows

end InfinitaryCombinatorics.Jensen.MorassTwo
