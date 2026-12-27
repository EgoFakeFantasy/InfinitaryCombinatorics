import MorassTwoCapPoint

/-! # Exact rows at the induced limit

The row at x has width x+1. Its greatest point maps to the greatest
point of every later row. This computes the horizontal rows directly
from the collapse, without choosing a new limit diagram.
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

namespace CapPanel
variable (pan : CapPanel Z D N U V H L θ R E W K)
include pan

theoremₛ read_map (p : Map_d V i H f) (ax : Rd_entry_d a x f)
    (r : AtRow_d R x i u y) : Rd_entry_d u y f := by
  have s : Edge_d V i a H x := ⟨_,p,ax⟩
  have ua := (pan.cap.rows.label (pan.original s)).mp (pan.source s r)
  obtain ⟨_,_,c,m⟩ := (pan.top.bounds pan.hl p ax).1
  have l := ua.inside (pan.top.row (pan.top.down pan.hl p.1) c).1 m
  obtain ⟨_,e⟩ := pan.top.get pan.hl p ⟨_,_,c,l⟩
  have eq := pan.literal (show Rect_d V i u a H _ x from ⟨f,p,e,ax⟩) r
  exact eq ▸ e

theoremₛ labels (xt : M.mem x θ) : Label_d E x y ↔ Le_d y x := by
  rw [pan.label_iff xt]
  obtain ⟨_,c⟩ := pan.last
  have lx : Pt_d V H x := ⟨_,_,c,xt⟩
  obtain ⟨_,ih⟩ := pan.lim.2.1
  constructor
  · intro h
    obtain ⟨_,_,d⟩ := pan.cover xt h
    obtain ⟨_,s,l⟩ := pan.site xt d
    have ua := (pan.cap.rows.label (pan.original s)).mp l
    obtain ⟨_,p,e⟩ := s
    have t := pan.read_map p e d
    rcases ua with rfl|lt
    · exact .inl (pan.top.value pan.hl p t e)
    exact .inr ((pan.top.strict pan.hl p t e).mp lt)
  rintro (rfl|yx)
  · obtain ⟨_,e⟩ := pan.top.reaches pan.hl _ ih _ lx
    exact pan.target_label xt (pan.endpoint e)
  have ly : Pt_d V H y := ⟨_,_,c,pan.target.transitive _ xt _ yx⟩
  obtain ⟨_,_,_,_,e⟩ := Ancestors_d.common pan.top pan.hl pan.lim ih ly lx
  have l := (pan.cap.rows.label (pan.original e.right)).mpr
    (.inr ((pan.top.rect_le pan.hl e).mpr yx))
  obtain ⟨_,r⟩ := pan.point e.right l
  rw [pan.literal e r]
  exact pan.target_label xt r

theoremₛ width (xt : M.mem x θ) (c : Cell_d E x w B) : M.SuccessorOf w x := by
  obtain ⟨s,_,h⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (pan.target.mem xt)
  have eq : w = s := by
    apply Z.1.eq_of_same_members
    intro y
    rw [Le_d.pred Z h,← pan.labels xt]
    exact ⟨fun m => ⟨_,_,c,m⟩,fun p => pan.stage.point xt c p⟩
  exact eq.symm ▸ h

theoremₛ narrow_rows (lim₀ : M.IsLimitOrdinal θ) : NarrowLevels_d E θ θ :=
  fun _ xt _ _ c => below_limit Z lim₀ xt (pan.width xt c)

theoremₛ endpoints (yt : M.mem y θ) (xy : M.mem x y) : Edge_d E x x y y := by
  obtain ⟨_,c⟩ := pan.last
  have lx : Pt_d V H x := ⟨_,_,c,pan.target.transitive _ yt _ xy⟩
  have ly : Pt_d V H y := ⟨_,_,c,yt⟩
  obtain ⟨_,ih⟩ := pan.lim.2.1
  obtain ⟨i,_,a,b,r⟩ := Ancestors_d.common pan.top pan.hl pan.lim ih lx ly
  have ab := (pan.top.rect_le pan.hl r).mpr xy
  have bn := pan.original r.right
  obtain ⟨_,d⟩ := tip Z pan.low.ord (pan.original r.left) bn
  have l := (pan.cap.rows.arrow bn).mpr ⟨ab,b,.inr ab,.inl rfl,d⟩
  exact (pan.point_edge yt).mpr ⟨i,a,b,a,b,r,⟨_,l,d.hit⟩,pan.endpoint r.left,pan.endpoint r.right⟩

end CapPanel

end InfinitaryCombinatorics.Jensen.MorassTwo
