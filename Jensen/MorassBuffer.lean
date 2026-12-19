import MorassWindows

/-! # Room at the top from straightening below it

An old arrow straight above x cannot run past the last point of a
window of order type u + 1, where u is the source width. Otherwise
its inverse on the window embeds u + 1 in u.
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

set_predicate Straight_d / straight_m (g z) in M :=
  ⟪∀ t b y, rd_entry0_sat_l(t,b,g) → z ∈ y → y ∈ b →
    ∃ a, rd_entry0_sat_l(a,y,g)⟫

set_predicate Straighten_d / straighten_m (D h) in M :=
  ⟪∀ j ∈ h, ∀ i x z, Edge_d(D,i,x,j,z) →
    ∃ g, Map_d(D,i,j,g) ∧ rd_entry0_sat_l(x,z,g) ∧ Straight_d(g,z)⟫

set_predicate Place_d / place_m (D F q j a y) in M :=
  ⟪∃ r, rd_entry0_sat_l(r,a,F) ∧ Shadow_d(D,r,q,j,y)⟫

namespace Window
variable (ctx : Window Z D κ P p F q u j z b)
include ctx

theoremₛ mq : M.mem q P := (ctx.rank.mem ctx.last).1

theoremₛ jk : M.mem j κ := (ctx.path ctx.mq).idx ctx.finish

theoremₛ at_end : Place_d D F q j u b := ⟨q,ctx.last,self_shadow _ ctx.finish⟩

theoremₛ place (a' : a = u ∨ M.mem a u) : ∃ y, Place_d D F q j a y := by
  rcases a' with rfl|au
  · exact ⟨_,ctx.at_end⟩
  obtain ⟨r,ra,y,d⟩ := ctx.all _ au
  exact ⟨y,r,ra,d⟩

theoremₛ isPoint (s : Place_d D F q j a y) : Pt_d D j y := by
  obtain ⟨_,r,d⟩ := s
  exact (ctx.path (ctx.rank.mem r).1).point d.entry

theoremₛ compare_pts (mp' : M.mem r P) (mt : M.mem t P)
    (s : Shadow_d D r q j x) (d : Shadow_d D t q j y)
    (rt : Below_d D r t) : M.mem x y := by
  have hr := ctx.path mp'
  have ht := ctx.path mt
  have hq := ctx.path ctx.mq
  obtain ⟨_,_,c⟩ := ctx.cell ctx.jk
  rcases (ctx.row ctx.jk c).1.compare_eq_l Z.1
      (ctx.point ctx.jk c (hr.point s.entry)) (ctx.point ctx.jk c (ht.point d.entry)) with rfl|l|l
  · exact (hr.ne rt Z (ctx.shadow_unique hr ht hq s d)).elim
  · exact l
  exact (ctx.asymm hr ht rt (ctx.shadow_order ht hr hq d s l).below).elim

theoremₛ after_start (s : Place_d D F q j a y) : M.mem z y := by
  obtain ⟨_,r,d⟩ := s
  exact ctx.compare_pts ctx.mp (ctx.rank.mem r).1 ctx.start d (ctx.rank.mem r).2

theoremₛ mono (s : Place_d D F q j a x) (d : Place_d D F q j e y)
    (ae : M.mem a e) : M.mem x y := by
  obtain ⟨_,ra,l⟩ := s
  obtain ⟨_,te,m⟩ := d
  exact ctx.compare_pts (ctx.rank.mem ra).1 (ctx.rank.mem te).1 l m ((ctx.rank.order ra te).mpr ae)

theoremₛ bound (c : Cell_d D i u A) (m : Map_d D i j g) (straight : Straight_d g z)
    (tv : Rd_entry_d t v g) : v = b ∨ M.mem v b := by
  obtain ⟨_,_,d⟩ := ctx.cell ctx.jk
  have f := ctx.arrow ctx.jk c d m
  have o := (ctx.row (ctx.down ctx.jk m.1) c).1
  rcases (ctx.row ctx.jk d).1.compare_eq_l Z.1 (f.fn.bound_l tv).2
      (ctx.toStage.point ctx.jk d (ctx.isPoint ctx.at_end)) with e|l|l
  · exact .inl e
  · exact .inr l
  obtain ⟨w,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) o
  obtainₛ X, read := ⟪a ∈ w | ∃ x y, x ∈ a ∧ Place_d(D,F,q,j,a,y) ∧ rd_entry0_sat_l(x,y,g)⟫
  obtain ⟨x,xb⟩ := straight _ _ _ tv (ctx.after_start ctx.at_end) l
  have ux := (read u).mpr ⟨s.predecessor_mem,x,b,(f.fn.bound_l xb).1,ctx.at_end,xb⟩
  obtain ⟨a,ax,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨u,ux⟩
  obtain ⟨_,k,y,ka,p',ky⟩ := (read a).mp ax
  have ku := (f.fn.bound_l ky).1
  obtain ⟨r,place'⟩ := ctx.place (.inr ku)
  have ry := ctx.mono place' p' ka
  obtain ⟨n,nr⟩ := straight _ _ _ ky (ctx.after_start place') ry
  exact (min k ((read k).mpr ⟨(s k).mpr (.inl ku),n,r,(f.strict nr ky).mpr ry,place',nr⟩) ka).elim

end Window

end InfinitaryCombinatorics.Jensen.Morass
