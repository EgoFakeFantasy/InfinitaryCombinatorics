import MorassLayerIndex
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # Reading injections without a global table

Use local parameters in the transitive set where the graph exists.
Only the domain and codomain have to be in the hull.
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

open YesMetaZFC.SetTheory.Internal

private def injQuery : UnarySchema 2 := {code :=
  closedₛ (Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2))}

theoremₛ VisibleLayer.injection (ctx : VisibleLayer Z ω U X γ V N Y)
    (ay : M.mem A Y) (ta : M.TransitiveSet A)
    (ba : M.mem β A) (ka : M.mem κ A) (bx : M.mem β X) (kx : M.mem κ X)
    (fa : M.mem f A) (inj : M.IsSetInjectionFromTo (pairs Z) f β κ) :
    ∃ g, M.mem g Y ∧ M.mem g A ∧ M.IsSetInjectionFromTo (pairs Z) g β κ := by
  let ne : Nonempty {x // M.mem x A} := ⟨⟨κ,ka⟩⟩
  let S := rt_model_l A ne
  let ρ := (⟨fun _ => ⟨κ,ka⟩,fun _ => ⟨κ,ka⟩⟩ : Env S 1).push ⟨β,ba⟩
  have read (g : S.Domain) :
      injQuery.denote ρ g ↔ M.IsSetInjectionFromTo (pairs Z) g.val β κ :=
    rt_injection_formula_l ta ne Z.1 (KP.exists_pair (ZF.modelsKP Z))
      (ρ.push g) .newest (.bound 1) (.bound 2)
  have inside (i : Fin 2) : M.mem (ρ.bound i).val X := by
    refine Fin.cases bx (fun _ => kx) i
  obtain ⟨g,gx,h⟩ := ctx.choose ay ta ne injQuery ρ inside
    ⟨⟨f,fa⟩,(read _).mpr inj⟩
  have gv := ctx.layer.tr ctx.hw _ (ctx.cut.right _ ay) _ g.property
  exact ⟨g.val,(ctx.cut _).mpr ⟨gx,gv⟩,g.property,(read _).mp h⟩

theoremₛ VisibleLayer.downward (ctx : VisibleLayer Z ω U X γ V N Y)
    (ay : M.mem A Y) (ta : M.TransitiveSet A)
    (ba : M.mem β A) (ka : M.mem κ A) (bx : M.mem β X) (kx : M.mem κ X)
    (sub : M.MemberSubset κ X)
    (fa : M.mem f A) (inj : M.IsSetInjectionFromTo (pairs Z) f β κ) :
    M.MemberSubset β X := by
  obtain ⟨g,gy,_,j⟩ := ctx.injection ay ta ba ka bx kx fa inj
  intro z zb
  obtain ⟨a,ak,e⟩ := j.1.2.2 _ zb
  have av := ctx.layer.tr ctx.hw _ (ctx.layer.tr ctx.hw _ (ctx.cut.right _ ay) _ ka) _ ak
  obtain ⟨t,ty,b⟩ := ctx.access.right (by decide) gy ((ctx.cut _).mpr ⟨sub _ ak,av⟩) e
  exact j.2 _ _ _ b e ▸ ctx.cut.left _ ty

end InfinitaryCombinatorics.Jensen.Morass
