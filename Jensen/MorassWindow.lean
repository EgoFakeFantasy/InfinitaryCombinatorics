import MorassSpanFactor

/-! # A common chart below a covering point

The image of a smaller carrier can be computed by its ordinal index
or by restricting the ambient collapse. The restricted chart carries
the entire instruction order at that carrier.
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

structure SpanChart (Z : M.Models ZF) (ω T A κ β U L X P S j i δ : M.Domain) : Prop where
  arc : Archive Z ω T A
  src : ∃ B W E, Level_d A U L B W E ∧ Shut_d B X
  chart : Chart Z ω U L X P S j
  bo : M.IsOrdinal β
  wk : M.mem ω κ
  kb : M.mem κ β
  tr : OrdinalTrace_d j P β δ
  ki : Rd_entry_d κ i j
  seg : M.MemberSubset i κ
  fixed : FixedBy_d j i

theoremₛ window_of_span (arc : Archive Z ω T A)
    (l : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (v : FirstSpan_d (pairs Z) ω A i δ P S D R F t)
    (red : Reduct X P j L B W s S D R t)
    (cc : Condensed Z ω U B W s κ p X i P D R t m j)
    (kx : M.mem κ X) (bo : M.IsOrdinal β) (wk : M.mem ω κ)
    (kb : M.mem κ β) (tr : OrdinalTrace_d j P β δ) :
    SpanChart Z ω T A κ β U L X P S j i δ := by
  have src := arc.good l.1
  have dst := arc.good v.1
  have cl := cc.hull.2.1.2.2.2.1
  obtain ⟨τ,a⟩ := (arc.read.mp l.1).2.1
  have fl := (arc.read.mp l.1).2.2.1.closed arc.hw a cc.hull.1 cl
  exact ⟨arc,⟨_,_,_,l.1,cl⟩,
    ⟨arc.hw,fl.1,cc.hull.1,src.tr,dst.tr,src.well,dst.well,cc.sy.iso,red.order,red.pull⟩,
    bo,wk,kb,tr,cc.mark kx,cc.db,cc.id⟩

namespace SpanChart
variable (win : SpanChart Z ω T A κ β U L X P S j i δ)
include win

theoremₛ floor : Floor_d (pairs Z) ω U X := by
  obtain ⟨B,W,E,l,cb⟩ := win.src
  obtain ⟨_,a⟩ := (win.arc.read.mp l).2.1
  exact (win.arc.read.mp l).2.2.1.closed win.arc.hw a win.chart.sub cb

theoremₛ layer : ∃ τ, Layer_d (pairs Z) ω τ U L := by
  obtain ⟨B,W,E,l,_⟩ := win.src
  exact (win.arc.read.mp l).2.1

theoremₛ lower (hb : M.mem η β) (hx : M.mem η X) (kh : M.mem κ η) :
    ∃ V N D R F, Layer_d (pairs Z) ω η V N ∧ Level_d A V N D R F := by
  obtain ⟨_,a⟩ := win.layer
  obtain ⟨_,_,_,l,_⟩ := win.src
  have o := win.bo.mem hb
  obtain ⟨V,N,v⟩ := layer_ex Z o (sub_comp ((win.bo.mem win.kb).transitive _ win.wk)
    (o.transitive _ kh))
  have h := ((a.stage win.arc.hw).2.2.2 _).mpr ⟨win.chart.sub _ hx,o⟩
  obtain ⟨D,R,F,b⟩ := win.arc.earlier l v (.inr (v.mem a win.arc.hw h))
  exact ⟨V,N,D,R,F,v,b⟩

theoremₛ visible (hb : M.mem η β) (hx : M.mem η X)
    (v : Layer_d (pairs Z) ω η V N) (b : Level_d A V N D R F) :
    M.mem V U ∧ M.mem V X ∧ Shut_d D X ∧ Shut_d F X := by
  obtain ⟨_,a⟩ := win.layer
  obtain ⟨_,_,_,l,cb⟩ := win.src
  have h := ((a.stage win.arc.hw).2.2.2 _).mpr ⟨win.chart.sub _ hx,win.bo.mem hb⟩
  have vu := v.mem a win.arc.hw h
  have vx := index_carrier win.arc.hw a v win.floor hx (win.chart.sub _ hx)
  exact ⟨vu,vx,win.arc.hierarchy.down b l vu win.chart.sub cb vx⟩

end SpanChart

end InfinitaryCombinatorics.Jensen.Morass
