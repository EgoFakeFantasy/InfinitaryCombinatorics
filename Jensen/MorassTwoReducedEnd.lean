import MorassTwoTrimEnd
import MorassTwoSmallPanels

/-! # A terminal row with a single code per action

The count at a small limit is uniform over the choice of the
lower extension. A bound on all its widths gives the lower arrow
bound via the ordinary diagram theorem.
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


set_predicate ReducedEnd_d / morassTwoReducedEnd_m (D U H T) in M :=
  ⟪∀ i ∈ H, ∀ a B, Cell_d(U,i,a,B) → ∀ m n,
    Leg_d(T,i,H,m) → Leg_d(T,i,H,n) → Equal_d(D,a,m,n) → Same_d(m,n)⟫

theoremₛ PanelRow.small (ctx : PanelRow Z D N U V H L θ R E A F J)
    (base : Base Z ω κ) (jt : M.SuccessorOf J θ) (hk : M.mem H κ) (tk : M.mem θ κ)
    (small : NarrowLevels_d F J κ) (old : ∀ i, M.mem i H → Light_d (pairs Z) κ U i) :
    SmallAtlas Z ω κ F J U H A θ := by
  have sub : M.MemberSubset J κ :=
    fun _ m => ((Le_d.pred Z jt).mp m).inside base.ord tk
  have st := ctx.front
  have l := st.diag.light_on base st.ord st.ord (fun _ h => h) sub small ctx.tj
  exact ⟨⟨st,ctx.ord,ctx.target,fun _ h _ _ c => ctx.inside_target h c,ctx.ready⟩,
    base,ctx.tj,hk,tk,l,old⟩

namespace TrimEnd_d
variable (trim : TrimEnd_d D U H θ T S)
include trim

theoremₛ reduced : ReducedEnd_d D U H S :=
  fun _ ih _ _ ci => (trim.2 _ ih _ _ ci).2.2

theoremₛ old_iff (app : Append_d U H T θ P) (jh : M.mem j H) :
    Leg_d S i j m ↔ Leg_d T i j m := by
  obtain ⟨_,a⟩ := trim.1
  exact (UpperAppend.before a jh).trans (UpperAppend.before app jh).symm

theoremₛ sub (Z : M.Models ZF) (app : Append_d U H T θ P)
    (tab : Morass.Table_d U H) (gh : M.SuccessorOf G H) (jg : M.mem j G)
    (h : Leg_d S i j m) : Leg_d T i j m := by
  rcases pred_cases Z gh jg with rfl|jh
  · obtain ⟨_,_,ci⟩ := tab.cell h.1
    exact (trim.2 _ h.1 _ _ ci).1 _ h
  exact (trim.old_iff app jh).mp h

theoremₛ lift (Z : M.Models ZF) (app : Append_d U H T θ P)
    (gh : M.SuccessorOf G H) (jg : M.mem j G) (ci : Cell_d T i a B) (h : Leg_d T i j m) :
    ∃ n, Leg_d S i j n ∧ Equal_d D a m n := by
  rcases pred_cases Z gh jg with rfl|jh
  · exact (trim.2 _ h.1 _ _ ((app.1 _ h.1 _ _).mp ci)).2.1 _ h
  exact ⟨m,(trim.old_iff app jh).mpr h,fun _ _ _ t => t,fun _ _ _ _ _ t => t,
    fun _ _ _ _ _ _ t => t⟩

theoremₛ cells (Z : M.Models ZF) (app : Append_d U H T θ P)
    (gh : M.SuccessorOf G H) (jg : M.mem j G) (c : Cell_d T j a B) :
    ∃ C, Cell_d S j a C := by
  obtain ⟨_,add⟩ := trim.1
  rcases pred_cases Z gh jg with rfl|jh
  · obtain ⟨rfl,_⟩ := (app.2 _ _).mp c
    exact ⟨_,add.last⟩
  exact ⟨_,(add.1 _ jh _ _).mpr ((app.1 _ jh _ _).mp c)⟩

theoremₛ tower (ctx : SmallAtlas Z ω κ D J U H A θ)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H)
    (small : NarrowLevels_d D J κ) (v : Realizes_d D U A H θ T)
    (st : Stages_d D S G) : Tower_d (pairs Z) κ D J S G H θ := by
  obtain ⟨_,add⟩ := trim.1
  have og := KP.successor_isOrdinal (ZF.modelsKP Z) ctx.ord gh
  refine ⟨ctx.tk,jt,ctx.old.diag,small,og,gh,st,⟨_,add.last⟩,
    UpperAppend.narrow Z add gh ctx.bound ctx.tn,?_⟩
  intro j jg
  rcases pred_cases Z gh jg with rfl|jh
  · exact trim.light ctx v
  exact fun _ _ c => ctx.upper _ jh _ _ ((add.1 _ jh _ _).mp c)

end TrimEnd_d

end InfinitaryCombinatorics.Jensen.MorassTwo
