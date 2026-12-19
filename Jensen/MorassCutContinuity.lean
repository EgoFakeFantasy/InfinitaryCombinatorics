import MorassExpandedBounds

/-! # Continuous endpoints and cofinal schedules

At a first loss generated over κ, the ordinal trace is cofinal
exactly when the visible instructions are cofinal. In that case
enlarging the seed preserves all the reflected bound requests.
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

theoremₛ ReflectedBounds_d.restrict (h : ReflectedBounds_d (pairs Z) ω B W s β X)
    (seg : Seg_d W s r) : ReflectedBounds_d (pairs Z) ω B W r β X := by
  intro q fin sub z zb zx v req
  apply h q fin sub z zb zx v
  rcases req with empty|⟨e,er,on',pred⟩
  · exact .inl empty
  refine .inr ⟨e,seg.1 _ er,on',?_⟩
  intro x
  rw [pred x]
  exact ⟨fun a => ⟨seg.1 _ a.1,a.2⟩,fun a => ⟨seg.2 _ er _ a.1 a.2,a.2⟩⟩

namespace Expanded
variable (ctx : Expanded Z ω U B W s κ β p i X r Y)
include ctx

theoremₛ all_of_cofinal (loc : Location_d (pairs Z) ω A β U L B W E s)
    (cof : ∀ z, M.mem z β → ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b) : r = s := by
  apply (earlier_or_eq Z (ctx.reach.seg ctx.src.ord)).resolve_left
  intro old
  have c := ctx.small.1.2.1
  obtain ⟨b,bb,hb,T,f,d⟩ := loc.2.2.2.2.2 r old p ctx.fp (sub_comp c.2.1 ctx.small.1.1)
    κ ctx.kb
  have sub := (ctx.reach.hull Z ctx.src.ord ctx.small.1).2.2 T
    ⟨sub_comp ((ctx.bo.mem ctx.kb).transitive _ ctx.ik) (sub_comp hb f.1),f.2⟩
  obtain ⟨z,zb,zx,bz⟩ := cof b bb
  exact KP.mem_irrefl_d (ZF.modelsKP Z) b
    ((ctx.bo.mem bb).transitive _ (d _ zb (sub _ zx)) _ bz)

theoremₛ cofinal_of_all (gen : Generates_d (pairs Z) ω U B s κ p)
    (bu : M.MemberSubset β U) (all : r = s) (zb : M.mem z β) :
    ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b := by
  subst r
  exact ctx.cofinal zb (gen.2.2.2 Y ctx.wide.2.1 _ (bu _ zb))

theoremₛ intermediate (ij : M.mem i j) (jk : M.mem j κ)
    (fix : Fix_d B r κ p j) :
    ReflectingHeight_d (pairs Z) ω U B W r κ β p j := by
  have o := ctx.bo.mem ctx.kb
  have c := ctx.wide.2.1
  have data := ctx.src.cut (ctx.reach.seg ctx.src.ord).1
  obtain ⟨T,k⟩ := data.hull (sub_comp (o.transitive _ jk) (sub_comp c.1 ctx.wide.1))
    (sub_comp c.2.1 ctx.wide.1) (sub_comp c.2.1 ctx.wide.1)
  have xt := (ctx.reach.hull Z ctx.src.ord ctx.small.1).seed_mono k
    ((o.mem jk).transitive _ ij)
  exact ⟨T,k,xt _ ctx.small.2.1,k.fix_iff.mp fix,ctx.reflects_between xt
    (k.seed_mono ctx.wide (o.transitive _ jk))⟩

end Expanded

end InfinitaryCombinatorics.Jensen.Morass
