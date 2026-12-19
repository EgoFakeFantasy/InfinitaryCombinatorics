import MorassRudimentarySlice
import YesMetaZFC.SetTheory.InnerModel.Separation.LocalParameters
import YesMetaZFC.Model.SetTheory.ProjectTarski

/-! # Elementarity inside a visible limit layer

For any transitive set in the slice, the collapse and the inclusion
of the slice compare all object formulas, with parameters. The
Tarski–Vaught witness is selected in the slice using the upstream
construction of a definable subset with local parameters.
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

theoremₛ VisibleLayer.choose (ctx : VisibleLayer Z ω U X γ V N Y)
    (ay : M.mem A Y) (ta : M.TransitiveSet A) (ha : Nonempty {x // M.mem x A})
    {n} (ψ : UnarySchema n) (ρ : Env (rt_model_l A ha) n)
    (par : ∀ i, M.mem (ρ.bound i).val X)
    (ex : ∃ x, ψ.denote ρ x) :
    ∃ x : (rt_model_l A ha).Domain, M.mem x.val X ∧ ψ.denote ρ x := by
  obtain ⟨d⟩ := ha
  obtain ⟨v,vy,va⟩ := ctx.witness ay d.property
  have av := ((ctx.cut _).mp ay).2
  obtain ⟨T,ty,read⟩ := rt_definable_params_l (ZF.modelsKP Z) ctx.rud ay ta
    ⟨v,va⟩ vy ψ ρ (fun i => (ctx.cut _).mpr
      ⟨par i,ctx.layer.tr ctx.hw _ av _ (ρ.bound i).property⟩)
  obtain ⟨u,sat⟩ := ex
  obtain ⟨q,qy,qt⟩ := ctx.witness ty ((read u.val).mpr ⟨u.property,sat⟩)
  obtain ⟨qa,s⟩ := (read _).mp qt
  exact ⟨⟨q,qa⟩,((ctx.cut _).mp qy).1,s⟩

theoremₛ VisibleLayer.elementary (ctx : VisibleLayer Z ω U X γ V N Y)
    (iso : Mc_iso_d X P j) (tr : M.TransitiveSet P) (map : Rd_entry_d A D j)
    (av : M.mem A V) (ta : M.TransitiveSet A)
    (ha : Nonempty {x // M.mem x A}) (hd : Nonempty {x // M.mem x D})
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l A ha) n) (η : Env (rt_model_l D hd) n)
    (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let lhs := rt_model_l A ha
  let rhs := rt_model_l D hd
  let E (y : rhs.Domain) (x : lhs.Domain) := Rd_entry_d x.val y.val j
  have ay := (ctx.cut _).mpr ⟨(iso.function.bound_l map).1,av⟩
  symm
  apply pc_tarski_l E ?_ ?_ ?_ φ closed η ρ par
  · intro y
    obtain ⟨x,e⟩ := iso.onto _ (tr _ (iso.function.bound_l map).2 _ y.property)
    exact ⟨⟨x,(iso.member _ _ _ _ e map).mpr y.property⟩,e⟩
  · intro _ _ _ _ e f
    exact (iso.member _ _ _ _ e f).symm
  intro m ψ ξ τ pairs ex
  obtain ⟨q,qx,s⟩ := ctx.choose ay ta ha ψ τ
    (fun i => (iso.function.bound_l (pairs i)).1) ex
  obtain ⟨b,_,e⟩ := iso.function.2.1 _ qx
  exact ⟨⟨b,(iso.member _ _ _ _ e map).mp q.property⟩,q,e,s⟩

end InfinitaryCombinatorics.Jensen.Morass
