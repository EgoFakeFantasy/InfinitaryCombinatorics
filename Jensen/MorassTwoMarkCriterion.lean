import MorassTwoManyMarks

/-! # A criterion using one early point

A small projection with one marked family recovers a large atlas.
Conversely every large induced atlas admits such a family inside
any specified stationary set. No choice of a terminal row is input.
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


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate OpenProjection_d / morassTwoOpenProjection_m (κ θ D U V L) in M using I :=
  ⟪ProjectionAt_d(D,κ,U,V,κ,L,θ) ∧ Low_d(κ,D) ∧ ∀ j ∈ κ, Light_d(κ,U,j)⟫

set_predicate LiftedLarge_d / morassTwoLiftedLarge_m (κ θ D U V) in M using I :=
  ⟪∃ R E A Q, InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧ LargeAtlas_d(κ,θ,E,U,A,Q)⟫

end

structure AtTop (Z : M.Models ZF) (κ θ D U V L : M.Domain) : Prop
    extends LimitProjection Z D κ U V κ L θ where
  lowRows : Low_d κ D
  light : ∀ j, M.mem j κ → Light_d (pairs Z) κ U j

theoremₛ openProjection_iff (Z : M.Models ZF) :
    OpenProjection_d (pairs Z) κ θ D U V L ↔ AtTop Z κ θ D U V L :=
  ⟨fun h => ⟨(projectionAt_iff Z).mp h.1,h.2.1,h.2.2⟩,
    fun h => ⟨(projectionAt_iff Z).mpr h.toLimitProjection,h.lowRows,h.light⟩⟩

theoremₛ LimitProjection.cofinal (ctx : LimitProjection Z D κ U V κ L θ) :
    CofinalRows_d U κ κ := by
  refine ⟨ctx.bound,?_⟩
  intro x xk
  obtain ⟨j,jk,xj⟩ := ctx.lim.2.2 x xk
  obtain ⟨_,_,c⟩ := ctx.up.1.cell jk
  have spans := ctx.up.spans ctx.low ctx.ord ctx.bound
  exact ⟨j,jk,_,_,c,(spans.dominates Z ctx.ord ctx.up jk c).below (ctx.up.ord jk c) xj⟩

namespace AtTop
variable (ctx : AtTop Z κ θ D U V L)
include ctx

theoremₛ large (base : Base Z ω κ) (m : ManyMarks_d (pairs Z) D U V κ θ) :
    LiftedLarge_d (pairs Z) κ θ D U V := by
  obtain ⟨R,E,A,t⟩ := ctx.induce_regular base
  have c : PanelLimit Z D κ U V κ L θ R E := ⟨⟨ctx.toLimitProjection,t.1⟩,t.2.1⟩
  obtain ⟨Q,x,b⟩ := c.paths m
  have copy := c.copies ctx.cofinal
  have st : Stage Z E κ := c.old_stage base.ord fun _ => ⟨ctx.cofinal.2 _,fun e => c.old_bound e⟩
  exact ⟨R,E,A,Q,t,st.diag,fun _ jk _ _ e => ctx.lowRows _ jk _ _ ((copy _ jk _ _).mp e),
    c.rows,⟨t.2.2.2.2.1,ctx.bound,ctx.light⟩,x,b⟩

theoremₛ large_iff_stationary (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (stat : Oc_stationary_d θ S) :
    LiftedLarge_d (pairs Z) κ θ D U V ↔ StationaryMarks_d (pairs Z) D U V κ θ S := by
  refine ⟨?_,fun h => ctx.large base h.many⟩
  rintro ⟨R,E,A,Q,t,_,_,_,_,x,b⟩
  have c : PanelLimit Z D κ U V κ L θ R E := ⟨⟨ctx.toLimitProjection,t.1⟩,t.2.1⟩
  exact c.shared base ht hu ctx.lowRows stat ⟨Q,x,b⟩

end AtTop

end InfinitaryCombinatorics.Jensen.MorassTwo
