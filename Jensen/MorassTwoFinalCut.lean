import MorassTwoReadInterval
import MorassTwoColumnGap

/-! # Final segments in a column order

A set of columns with no least member gives an internal final segment
with no least member. Its representatives on any one row have a minimum.
Everything here uses separation and ordinal minima inside the model.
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


set_predicate InFinal_d / morassTwoInFinal_m (B i u) in M :=
  ⟪∃ r ∈ B, rd_entry0_sat_l(i,u,r)⟫

set_predicate RowFloor_d / morassTwoRowFloor_m (B i u) in M :=
  ⟪InFinal_d(B,i,u) ∧ ∀ v ∈ u, ¬ InFinal_d(B,i,v)⟫

structure FinalCut (Z : M.Models ZF) (D N U V H p B : M.Domain) : Prop
    extends Along Z D N U V H p where
  ne : ∃ r, M.mem r B
  col : ∀ {r}, M.mem r B → Column_d D U p r
  lower : ∀ {r}, M.mem r B → ∃ s, M.mem s B ∧ ColumnLt_d s r
  upper : ∀ {r s}, M.mem r B → Column_d D U p s → ColumnLt_d r s → M.mem s B

theoremₛ Along.final_cut (ctx : Along Z D N U V H p) (bad : ¬ ColumnMin_d D U p) :
    ∃ B, FinalCut Z D N U V H p B := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro X sub ne
  apply Classical.byContradiction
  intro least
  have below (r) (rx : M.mem r X) : ∃ s, M.mem s X ∧ ColumnLt_d s r := by
    apply Classical.byContradiction
    exact fun h => least ⟨r,rx,fun s sx l => h ⟨s,sx,l⟩⟩
  obtain ⟨Y,all⟩ := ctx.column_set
  obtainₛ B, read := ⟪r ∈ Y | ∃ s ∈ X, ColumnLt_d(s,r)⟫
  have inc : M.MemberSubset X B :=
    fun r rx => (read _).mpr ⟨(all _).mpr (sub r rx),below r rx⟩
  have col (r) (rb : M.mem r B) := (all _).mp ((read _).mp rb).1
  obtain ⟨r,rx⟩ := ne
  refine no ⟨B,ctx,⟨r,inc r rx⟩,fun h => col _ h,?_,?_⟩
  · intro r rb
    obtain ⟨s,sx,l⟩ := ((read _).mp rb).2
    exact ⟨s,inc s sx,l⟩
  intro r s rb cs l
  obtain ⟨t,tx,h⟩ := ((read _).mp rb).2
  exact (read _).mpr ⟨(all _).mpr cs,t,tx,ctx.column_trans (sub t tx) (col r rb) cs h l⟩

namespace FinalCut
variable (ctx : FinalCut Z D N U V H p B)
include ctx

theoremₛ site (h : InFinal_d B i u) : FibrePoint_d D p i u := by
  obtain ⟨_,rb,entry⟩ := h
  exact (ctx.col rb).site entry

theoremₛ floor (h : InFinal_d B i u) : ∃ v, RowFloor_d B i v := by
  obtain ⟨W,labels⟩ := path_bound Z D
  have bound {t} (ht : InFinal_d B i t) : M.mem t W := by
    obtain ⟨_,_,l⟩ := ctx.site ht
    exact labels _ _ l
  obtainₛ X, read := ⟪t ∈ W | InFinal_d(B,i,t)⟫
  obtain ⟨v,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨u,(read _).mpr ⟨bound h,h⟩⟩
  exact ⟨v,((read _).mp m).2,fun t tv ht => min t ((read _).mpr ⟨bound ht,ht⟩) tv⟩

theoremₛ le (f : RowFloor_d B i u) (h : InFinal_d B i v) : Le_d u v := by
  rcases ctx.compare (ctx.site f.1) (ctx.site h) with eq|lt|lt
  · exact .inl eq
  · exact .inr lt
  exact (f.2 _ lt h).elim

theoremₛ upward (f : InFinal_d B i u) (h : FibrePoint_d D p i v) (uv : M.mem u v) :
    InFinal_d B i v := by
  obtain ⟨r,rb,ir⟩ := f
  obtain ⟨s,cs,is'⟩ := ctx.column h
  exact ⟨s,ctx.upper rb cs ⟨_,_,_,ir,is',uv⟩,is'⟩

theoremₛ moves (step : Rise_d D U p i u j v) : InFinal_d B i u ↔ InFinal_d B j v := by
  constructor
  · rintro ⟨r,rb,h⟩
    exact ⟨r,rb,((ctx.col rb).read h).mpr (ctx.after step)⟩
  rintro ⟨r,rb,h⟩
  exact ⟨r,rb,((ctx.col rb).read h).mpr (ctx.after step).symm⟩

end FinalCut

end InfinitaryCombinatorics.Jensen.MorassTwo
