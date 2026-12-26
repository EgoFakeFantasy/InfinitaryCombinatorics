import MorassTwoResetLaw

/-! # The widths of the induced lower diagram

At a proper limit the index set is small. In a fixed point row
we cover the ranks first by stages and then by values of the
old row at that stage. Both unions are internal.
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


set_predicate ColumnFrom_d / morassTwoColumnFrom_m (T i y) in M :=
  ⟪∃ u, AtColumn_d(T,i,u,y)⟫

namespace Along
variable (ctx : Along Z D N U V H p)
include ctx

theoremₛ small_image (base : Base Z ω κ) (small : NarrowLevels_d D N κ)
    (rank : ColumnRank_d D U p T w) (ih : M.mem i H)
    (all : ∀ y, M.mem y X → ColumnFrom_d T i y) : Few_d (pairs Z) κ X := by
  obtain ⟨a,e⟩ := ctx.path.get ih
  have an' := ctx.inside e
  obtain ⟨v,A,c⟩ := ctx.low.cell an'
  let ρ : Env M 2 := (⟨fun _ => T,fun _ => T⟩ : Env M 1).push i
  let φ : BinarySchema 2 :=
    {code := closedₛ morassTwoAtColumn_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read u y : φ.denote ρ u y ↔ AtColumn_d T i u y :=
    readₛ morassTwoAtColumn_sat_l Z.1 ..
  apply base.cover φ ρ (few_mem Z (small _ an' _ _ c))
  · intro u _ B cut
    exact base.one fun _ _ y z => rank.single Z
      ((read _ _).mp ((cut _).mp y).2) ((read _ _).mp ((cut _).mp z).2)
  intro y yx
  obtain ⟨u,h⟩ := all _ yx
  obtain ⟨_,g,t⟩ := rank.source h
  obtain rfl := ctx.path.eq e g
  exact ⟨u,ctx.low.point an' c t,(read _ _).mpr h⟩

theoremₛ small_rank (base : Base Z ω κ) (small : NarrowLevels_d D N κ)
    (hk : M.mem H κ) (rank : ColumnRank_d D U p T w) : M.mem w κ := by
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  let φ : BinarySchema 1 := {code := closedₛ morassTwoColumnFrom_m (.bound 2) (.bound 1) .newest}
  have read i y : φ.denote ρ i y ↔ ColumnFrom_d T i y :=
    readₛ morassTwoColumnFrom_sat_l Z.1 ..
  apply Few_d.below _ base.reg.isCardinal rank.1
  apply base.cover φ ρ (few_mem Z hk)
  · intro i ih X cut
    exact ctx.small_image base small rank ih fun _ x => (read _ _).mp ((cut _).mp x).2
  intro y yw
  obtain ⟨i,u,m⟩ := rank.covers yw
  obtain ⟨_,a,_⟩ := rank.source m
  exact ⟨i,ctx.path.idx a,(read _ _).mpr ⟨u,m⟩⟩

end Along

theoremₛ PanelLimit.narrow (ctx : PanelLimit Z D N U V H L θ R E)
    (base : Base Z ω κ) (small : NarrowLevels_d D N κ) (hk : M.mem H κ) :
    NarrowLevels_d E θ κ := by
  intro y yt w B c
  obtain ⟨_,t⟩ := ctx.rank_row yt c
  obtain ⟨_,a,b⟩ := ctx.cols.2 _ yt _ _ t
  exact (ctx.along a).small_rank base small hk b

theoremₛ PanelLimit.narrow_union (ctx : PanelLimit Z D N U V H L θ R E)
    (base : Base Z ω κ) (small : NarrowLevels_d D N κ) (hk : M.mem H κ)
    (tk : M.mem θ κ) (resets : ResetsAt_d V H) (jt : M.SuccessorOf J θ) :
    ∃ F, DirectLower_d E θ F ∧ Stage Z F J ∧ NarrowLevels_d F J κ :=
  lower_union base (ctx.target_limit resets) tk ctx.stage (ctx.narrow base small hk) jt

end InfinitaryCombinatorics.Jensen.MorassTwo
