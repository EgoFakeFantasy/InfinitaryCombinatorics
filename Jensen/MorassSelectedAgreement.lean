import MorassCommonPrefix

/-! # A common prefix for all selected charts at a fixed index

The witnesses for the two charts may come from different hulls
and have different labels and domain lengths. Only the row index
and one value need to coincide.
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

theoremₛ packed_tables (hw : M.IsOmega ω) (node : Node_d (pairs Z) ω U U L B W E)
    (pack : Rd_triple_d P T G A) (k : KPair_d M A J D)
    (h : Hull_d U B E i p p X) (m : M.mem P p) : M.mem J X ∧ M.mem D X := by
  have ax := (hull_triple hw node pack h m).2.2
  obtain ⟨_,⟨_,l⟩,_,_,a⟩ := node
  have o := l.well hw
  have pre := (a.closed hw o h.1).mp h.2.1.2.2.2.2
  exact (pre.all Z hw (l.tr hw) o h.1).kpair (by decide) ax k

theoremₛ selected_agreement (base : Base Z ω κ) (o : M.IsOrdinal θ)
    (node : Node_d (pairs Z) ω U U L B W E)
    (pack : Rd_triple_d P T G A) (k : KPair_d M A J D)
    (table : InjectionTable_d (pairs Z) κ θ J) (rev : ReverseTable_d (pairs Z) κ θ D)
    (r : LabelSet_d θ κ U B E P R) (q : ChartSelection_d κ U B E P μ R Q)
    (i : M.Domain) : Agree_d i Q := by
  intro F H x y t m n e d
  obtain ⟨a,_,p,pp,X,V,j,h,iso,tr,fix,ki,inv⟩ := (q _ _).mp m
  obtain ⟨b,_,s,ps,Y,W,l,g,iso',tr',fix',ki',inv'⟩ := (q _ _).mp n
  obtain ⟨_,_,_,_,u⟩ := (r _ _).mp a
  obtain ⟨_,_,_,_,v⟩ := (r _ _).mp b
  have tt := (u.arrow.2.fn.bound_l e).2
  have tx := (iso.function.bound_l (inv _ _ e)).1
  have ty := (iso'.function.bound_l (inv' _ _ d)).1
  obtain ⟨jx,dx⟩ := packed_tables base.hw node pack k h pp
  obtain ⟨jy,dy⟩ := packed_tables base.hw node pack k g ps
  obtain ⟨_,layer⟩ := node.2.1
  have tu := layer.tr base.hw
  have read := node.2.2.2.2.reads base.hw tu (layer.well base.hw)
  have xy := same_trace_below Z tu read table rev h.1 g.1 h.2.1.2.2.2.2 g.2.1.2.2.2.2
    jx jy dx tt tx ty (trace_index iso ki fix) g.2.1.1
  have yx := same_trace_below Z tu read table rev g.1 h.1 g.2.1.2.2.2.2 h.2.1.2.2.2.2
    jy jx dy tt ty tx (trace_index iso' ki' fix') h.2.1.1
  exact shared_prefix Z (o.mem tt) iso iso' tr tr' xy yx u.arrow.2 v.arrow.2
    (base.ord.mem v.arrow.1) inv inv' e d

end InfinitaryCombinatorics.Jensen.Morass
