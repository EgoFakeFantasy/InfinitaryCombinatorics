import MorassTwoCommonSlots

/-! # One internal set for all the requests

Encode each chart as the same ordered quadruple used for
track records. The two domains and the two graphs are bounded
independently of the marks and of the answer to the request.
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

set_predicate ReadyChart_d / morassTwoReadyChart_m (u α m σ β f t) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(σ) ∧ Formula.satisfies_isOrdinal_iff(β) ∧
    (∀ z ∈ β, z ∈ α) ∧ Arrow_d(σ,u,f) ∧ Arrow_d(σ,β,t) ∧ FitsMarks_d(m,f,t)⟫

set_predicate ChartKey_d / morassTwoChartKey_m (u α m z) in M :=
  ⟪∃ σ β f t, TrackCode_d(z,σ,β,f,t) ∧ ReadyChart_d(u,α,m,σ,β,f,t)⟫

theoremₛ ReadyChart_d.marking (p : ReadyChart_d u α m σ β f t)
    (Z : M.Models ZF) (ou : M.IsOrdinal u) : MarkSpan Z σ u β f t :=
  ⟨p.1,ou,p.2.1,p.2.2.2.1,p.2.2.2.2.1⟩

theoremₛ MarkSpan.source (ctx : MarkSpan Z σ u β f t) : M.MemberSubset σ u := by
  suffices Le_d σ u from this.sub ctx.ou
  apply Classical.byContradiction
  intro bad
  have us := Le_d.lt_of_not_rev Z ctx.ou ctx.os bad
  obtainₛ A, read := ⟪x ∈ σ | ∃ y ∈ x, rd_entry0_sat_l(x,y,f)⟫
  obtain ⟨_,e⟩ := ctx.old.get us
  obtain ⟨x,h,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨us,_,(ctx.old.fn.bound_l e).2,e⟩⟩
  obtain ⟨xs,y,yx,xy⟩ := (read x).mp h
  have ys := ctx.os.transitive _ xs _ yx
  obtain ⟨_,p⟩ := ctx.old.get ys
  exact min _ ((read _).mpr ⟨ys,_,(ctx.old.strict p xy).mp yx,p⟩) yx

theoremₛ chart_pool (Z : M.Models ZF) (ou : M.IsOrdinal u) (α m : M.Domain) :
    ∃ P, ∀ z, M.mem z P ↔ ChartKey_d u α m z := by
  let I := pairs Z
  obtainₛ A, powA := ⟪𝒫(u)⟫
  obtainₛ B, powB := ⟪𝒫(α)⟫
  obtainₛ C, uu := ⟪u × u⟫ using I
  obtainₛ D, ua := ⟪u × α⟫ using I
  obtainₛ E, powE := ⟪𝒫(C)⟫
  obtainₛ F, powF := ⟪𝒫(D)⟫
  obtainₛ G, ab := ⟪A × B⟫ using I
  obtainₛ H, ef := ⟪E × F⟫ using I
  obtainₛ T, gh := ⟪G × H⟫ using I
  obtainₛ P, read := ⟪z ∈ T | ChartKey_d(u,α,m,z)⟫
  refine ⟨P,fun z => (read z).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  obtain ⟨σ,β,f,t,⟨x,y,zp,xp,yp⟩,r⟩ := p
  have ctx := r.marking Z ou
  have sub := ctx.source
  refine (gh _).mpr ⟨x,(ab _).mpr ⟨σ,(powA _).mpr sub,β,(powB _).mpr r.2.2.1,xp⟩,
    y,(ef _).mpr ⟨f,(powE _).mpr ?_,t,(powF _).mpr ?_,yp⟩,zp⟩
  · intro a h
    obtain ⟨_,k,_,l,e⟩ := ctx.old.fn.1 _ h
    exact (uu _).mpr ⟨_,sub _ k,_,l,e⟩
  intro a h
  obtain ⟨_,k,_,l,e⟩ := ctx.new.fn.1 _ h
  exact (ua _).mpr ⟨_,sub _ k,_,r.2.2.1 _ l,e⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
