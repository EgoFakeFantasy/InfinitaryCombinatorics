import MorassTwoPanelCode

/-! # Every cut of the three actions is an embedding

Prove the laws on the whole cut without extending the ordinary
map to its own endpoint. In particular, check critical points
even when the next source level skips a target interval.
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


structure PanelCut (Z : M.Models ZF) (D N U V H L θ R E i f m a x : M.Domain) : Prop
    extends PanelLimit Z D N U V H L θ R E where
  ordinary : Map_d V i H f
  hit : Rd_entry_d a x f
  over : PanelOver_d D U V H R E i f m

namespace PanelCut
variable (ctx : PanelCut Z D N U V H L θ R E i f m a x)
include ctx

theoremₛ edge (h : Rd_entry_d b y f) : Edge_d V i b H y := ⟨_,ctx.ordinary,h⟩

theoremₛ oa : M.IsOrdinal a := ctx.low.ord.mem (ctx.original (ctx.edge ctx.hit))

theoremₛ segment (l : Le_d b a) : ∃ y, Le_d y x ∧ Rd_entry_d b y f := by
  rcases l with rfl|ba
  · exact ⟨_,.inl rfl,ctx.hit⟩
  obtain ⟨_,_,c,t⟩ := (ctx.top.bounds ctx.hl ctx.ordinary ctx.hit).1
  have b₀ := (ctx.top.row (ctx.top.down ctx.hl ctx.ordinary.1) c).1.transitive _ t _ ba
  obtain ⟨_,r⟩ := ctx.top.get ctx.hl ctx.ordinary ⟨_,_,c,b₀⟩
  exact ⟨_,.inr ((ctx.top.strict ctx.hl ctx.ordinary r ctx.hit).mp ba),r⟩

theoremₛ level (l : Le_d b a) : Level_d m b y ↔ Rd_entry_d b y f := by
  obtain ⟨_,_,t⟩ := ctx.segment l
  exact ctx.over.1 _ _ t _

theoremₛ points (h : Rd_entry_d b y f) (u₀ : Label_d E b u) :
    Point_d m b u v ↔ AtRow_d R y i u v := ctx.over.2.1 _ _ _ _ h u₀

theoremₛ images (s : Rd_entry_d b y f) (t : Rd_entry_d c z f) (l : Leg_d E b c e) :
    Image_d m b c e g ↔ PanelGraph_d D U V H R y z i b c e g :=
  ctx.over.2.2 _ _ _ _ _ _ s t l

theoremₛ functions : Functions_d E a x m := by
  refine ⟨?_,?_,?_⟩
  · intro b ba
    obtain ⟨_,l,t⟩ := ctx.segment ba
    exact ⟨_,l,(ctx.level ba).mpr t,fun _ h => ctx.top.value ctx.hl ctx.ordinary
      ((ctx.level ba).mp h) t⟩
  · intro b y u ba h d
    have t := (ctx.level ba).mp h
    have e := ctx.edge t
    have yt := ctx.terminal e
    obtain ⟨_,z⟩ := ctx.point e ((ctx.previous_label (ctx.former e)).mp d)
    exact ⟨_,(ctx.label_iff yt).mpr (ctx.target_label yt z),(ctx.points t d).mpr z,
      fun _ k => ctx.value yt ((ctx.points t d).mp k) z⟩
  intro b c y z e ca l h d
  have t := (ctx.level ca).mp h
  have s := (ctx.level (.inr (ca.below ctx.oa d.1))).mp l
  have k := (ctx.previous_leg (ctx.former (ctx.edge t))).mp d
  have pan : Panel_d D V H y z i b c e := ⟨⟨_,ctx.ordinary,s,t⟩,k⟩
  obtain ⟨_,w⟩ := ctx.graph pan
  exact ⟨_,ctx.leg w,(ctx.images s t d).mpr w,fun _ u =>
    ctx.graph_eq ((ctx.images s t d).mp u) w⟩

theoremₛ ordered_cut : Order_d E a x m := by
  refine ⟨(ctx.level (.inl rfl)).mpr ctx.hit,?_,?_,?_⟩
  · intro b c y z bc ca l h
    exact (ctx.top.strict ctx.hl ctx.ordinary
      ((ctx.level (.inr (ca.below ctx.oa bc))).mp l) ((ctx.level ca).mp h)).mp bc
  · intro b u v p q ba d t uv hu hv
    obtain ⟨_,_,r⟩ := ctx.segment ba
    exact (ctx.strict (ctx.terminal (ctx.edge r))
      ((ctx.points r d).mp hu) ((ctx.points r t).mp hv)).mp uv
  intro b y u v ba d h t
  have e := (ctx.level (.inr ba)).mp h
  have yt := ctx.terminal (ctx.edge e)
  obtain ⟨_,o,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (ctx.target.mem yt)
  have xt := ctx.terminal (ctx.edge ctx.hit)
  have yx := (ctx.top.strict ctx.hl ctx.ordinary e ctx.hit).mp ba
  have l := Le_d.succ_le Z s o (ctx.target.mem xt) yx
  exact ctx.critical (ctx.edge e) (ctx.previous_crit (ctx.former (ctx.edge ctx.hit)) ba d)
    ((ctx.points e d.label).mp t) s (l.inside ctx.target xt)

theoremₛ horizontal : Horizontal_d E a m := by
  intro b c d e g h p q r da u v w mult t₁ t₂ t₃
  obtain ⟨_,_,bd⟩ := ctx.segment (.inr (da.below ctx.oa w.1))
  obtain ⟨_,_,cd⟩ := ctx.segment (.inr (da.below ctx.oa v.1))
  obtain ⟨_,_,dd⟩ := ctx.segment da
  exact ctx.product ((ctx.images bd cd u).mp t₁) ((ctx.images cd dd v).mp t₂)
    ((ctx.images bd dd w).mp t₃) mult

theoremₛ natural_cut : Natural_d E a m := by
  intro b c e u v g p q ca w uv t l h
  obtain ⟨_,_,s⟩ := ctx.segment (.inr (ca.below ctx.oa w.1))
  obtain ⟨_,_,r⟩ := ctx.segment ca
  have im := (ctx.images s r w).mp t
  have lab := ctx.low.bounds (ctx.original (ctx.edge r)) im.src.leg uv
  exact ctx.natural im uv
    ((ctx.points s ((ctx.previous_label (ctx.former (ctx.edge s))).mpr lab.1)).mp l)
    ((ctx.points r ((ctx.previous_label (ctx.former (ctx.edge r))).mpr lab.2)).mp h)

theoremₛ embedding : Embedding_d E a x m :=
  ⟨ctx.functions,ctx.ordered_cut,ctx.horizontal,ctx.natural_cut⟩

end PanelCut

end InfinitaryCombinatorics.Jensen.MorassTwo
