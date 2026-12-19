import MorassSelectedAgreement

/-! # Monotonicity of the traces at every shared label

A row can end strictly above the shared value. The order of the
two row indices suffices to transfer each preceding label.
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

theoremₛ before_in_range (iso : Mc_iso_d X V j)
    (p : Arrow_d u θ F) (uo : M.IsOrdinal u)
    (inv : ∀ a b, Rd_entry_d a b F → Rd_entry_d b a j)
    (e : Rd_entry_d x t F) (zt : M.mem z t) (zx : M.mem z X) :
    ∃ y, M.mem y x ∧ Rd_entry_d y z F := by
  obtain ⟨y,_,m⟩ := iso.function.2.1 z zx
  have yx := (iso.member _ _ _ _ m (inv x t e)).mp zt
  obtain ⟨w,n⟩ := p.get (uo.transitive _ (p.fn.bound_l e).1 _ yx)
  exact ⟨y,yx,iso.injective _ _ _ (inv _ _ n) m ▸ n⟩

theoremₛ selected_monotone (base : Base Z ω κ)
    (node : Node_d (pairs Z) ω U U L B W E)
    (pack : Rd_triple_d P T G A) (k : KPair_d M A J D)
    (table : InjectionTable_d (pairs Z) κ θ J) (rev : ReverseTable_d (pairs Z) κ θ D)
    (r : LabelSet_d θ κ U B E P R) (q : ChartSelection_d κ U B E P μ R Q)
    (ij : M.MemberSubset i j) (m : Rd_entry_d i F Q) (n : Rd_entry_d j H Q)
    (e : Rd_entry_d x t F) (d : Rd_entry_d y t H)
    (ax : M.mem a x) (az : Rd_entry_d a z F) :
    ∃ b, M.mem b y ∧ Rd_entry_d b z H := by
  obtain ⟨a₀,_,p,pp,X,V,f,h,iso,_,fix,ki,inv⟩ := (q _ _).mp m
  obtain ⟨b₀,_,s,ps,Y,W,l,g,iso',_,_,_,inv'⟩ := (q _ _).mp n
  obtain ⟨_,_,_,_,u⟩ := (r _ _).mp a₀
  obtain ⟨_,_,_,_,v⟩ := (r _ _).mp b₀
  have tt := (u.arrow.2.fn.bound_l e).2
  have tx := (iso.function.bound_l (inv _ _ e)).1
  have ty := (iso'.function.bound_l (inv' _ _ d)).1
  obtain ⟨jx,dx⟩ := packed_tables base.hw node pack k h pp
  obtain ⟨jy,_⟩ := packed_tables base.hw node pack k g ps
  obtain ⟨_,layer⟩ := node.2.1
  have tu := layer.tr base.hw
  have read := node.2.2.2.2.reads base.hw tu (layer.well base.hw)
  have xy := same_trace_below Z tu read table rev h.1 g.1 h.2.1.2.2.2.2 g.2.1.2.2.2.2
    jx jy dx tt tx ty (trace_index iso ki fix) (sub_comp ij g.2.1.1)
  have zt := (u.arrow.2.strict az e).mp ax
  exact before_in_range iso' v.arrow.2 (base.ord.mem v.arrow.1) inv' d zt
    (xy z zt (iso.function.bound_l (inv _ _ az)).1)

end InfinitaryCombinatorics.Jensen.Morass
