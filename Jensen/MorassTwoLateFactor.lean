import MorassTwoSplitTransport

/-! # Moving an entire block of gaps past a bound

Take the fresh factor supplied at a successor and carry it to the
top. The coordinate bound and the family of old marked inputs are
both fixed before the factor is chosen.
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

set_predicate LateFactor_d / morassTwoLateFactor_m (D a ξ n g t c) in M :=
  ⟪∃ b e v, c ∈ b ∧ TailFactor_d(D,a,ξ,n,b,e,v) ∧
    ∀ l k u z, rd_entry0_sat_l(l,k,t) → rd_entry0_sat_l(k,u,g) →
      rd_entry0_sat_l(u,z,e) → ArrowGap_d(v,z)⟫

theoremₛ LateFactor_d.restrict (late : LateFactor_d D a ξ n g t c)
    (sub : ∀ i k, Rd_entry_d i k s → ∃ j, Rd_entry_d j k t) :
    LateFactor_d D a ξ n g s c := by
  obtain ⟨b,e,v,l,p,r⟩ := late
  refine ⟨b,e,v,l,p,?_⟩
  intro i k u z ik ku uz
  obtain ⟨_,jk⟩ := sub _ _ ik
  exact r _ _ _ _ jk ku uz

theoremₛ FreshGaps_d.late (fresh : FreshGaps_d D U i x z j y w d s f)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (br : BranchAction_d D U k)
    (before : BeforeRails_d U k ξ l c) (li : M.mem l i)
    (sq : MarkedSquare_d D U j k y a w ξ f g p q h h)
    (carry : Rung_d D U j y w d k a ξ n)
    (old : RowMark_d D y σ f) (new : RowMark_d D a γ g)
    (as' : Arrow_d δ σ s) (ah : Arrow_d σ γ h) (at' : Arrow_d δ γ t)
    (prod : Product_d s h t) : LateFactor_d D a ξ n g t c := by
  obtain ⟨_,_,_,_,_,_,_,_,cj,ck,rail,_,_,u,pg,_,pull,_⟩ := sq
  obtain ⟨r,f₀,g₀,split,factor,gaps⟩ := fresh
  obtain ⟨b,e,v,tail,im⟩ := factor.transport ctx kh rail carry
  have bound := split.above ctx kh rail before li factor.2.1.1 im.2.1
  obtain ⟨wc,ξb,_⟩ := rail.bounds ctx kh cj ck
  have wn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ kh _ rail.1.1) _ _ cj) wc
  have ξn := ctx.low.down (ctx.bound _ kh _ _ ck) ξb
  have rn := ctx.low.down wn factor.2.1.1
  have an' := ctx.low.down ξn carry.2.1.1
  obtain ⟨_,_,cy,af⟩ := old
  obtain ⟨_,_,_,ag⟩ := new
  refine ⟨b,e,v,bound,tail,?_⟩
  intro _ _ _ _ lt₀ tu ue
  obtain ⟨_,lb,bt⟩ := prod.middle as'.fn ah.fn at'.fn lt₀
  obtain ⟨_,ba⟩ := af.get (as'.fn.bound_l lb).2
  have label : Label_d D y _ := ⟨_,_,cy,(af.fn.bound_l ba).2⟩
  obtain ⟨_,au⟩ := ctx.low.get an' u label
  obtain rfl := ag.eq (pull.1 _ _ _ _ ba bt au) tu
  obtain ⟨_,az⟩ := ctx.low.get rn factor.1 label
  exact im.gap ctx kh br factor.1 tail.1 (pg.2.1 _ _ label au) az ue
    (gaps _ _ _ _ lb ba az)

end InfinitaryCombinatorics.Jensen.MorassTwo
