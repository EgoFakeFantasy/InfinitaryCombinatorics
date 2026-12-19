import MorassProtectedLayer
import MorassClubCharts

/-! # Reading a full hull chart

Recover the schedule and the condensation map for the given hull
by uniqueness of the transitive collapse. A bounded graph is fixed
once the index is above both coordinate sets.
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

theoremₛ layer_chart (hw : M.IsOmega ω)
    (node : Node_d (pairs Z) ω U U L B W E)
    (h : Hull_d U B E i p p X) (iso : Mc_iso_d X V j)
    (tr : M.TransitiveSet V) :
    (∃ η N, Layer_d (pairs Z) ω η V N ∧ Chart Z ω U L X V N j) ∧ Access Z U L X 8 ∧ Floor_d (pairs Z) ω U X := by
  obtain ⟨_,⟨_,l⟩,base,_,agenda⟩ := node
  have f := base.closed hw l h.1 h.2.1.2.2.2.1
  have o := l.well hw
  have pre := (agenda.closed hw o h.1).mp h.2.1.2.2.2.2
  refine ⟨?_,pre.all Z hw (l.tr hw) o h.1,f⟩
  obtain ⟨_,_,_,_,_,r,c⟩ := l.condenses hw X h.1 f
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
    c.1.toMc_map_d iso.toMc_map_d (r.tr hw) tr
  exact ⟨_,_,r,c.chart hw l r h.1 f⟩

theoremₛ full_chart (hw : M.IsOmega ω)
    (node : Node_d (pairs Z) ω U U L B W E)
    (h : Hull_d U B E i p p X) (iso : Mc_iso_d X V j)
    (tr : M.TransitiveSet V) :
    (∃ N, Chart Z ω U L X V N j) ∧ Access Z U L X 8 ∧ Floor_d (pairs Z) ω U X := by
  obtain ⟨⟨_,_,_,c⟩,a,f⟩ := layer_chart hw node h iso tr
  exact ⟨⟨_,c⟩,a,f⟩

theoremₛ fixed_graph (c : Chart Z ω U L X V N j)
    (a : Access Z U L X 8) (fix : FixedBy_d j i)
    (r : Rd_entry_d f g j) (fn : Fn0_d b μ f)
    (bi : M.MemberSubset b i) (mi : M.MemberSubset μ i) : f = g := by
  have point (p) (m : M.mem p f) : Rd_entry_d p p j := by
    obtain ⟨x,xb,y,ym,k⟩ := fn.1 _ m
    have dx := fix _ (bi _ xb)
    have dy := fix _ (mi _ ym)
    have e : Rd_entry_d x y f := ⟨p,k,m⟩
    obtain ⟨q,qx,_,l⟩ := a.entry (by decide) (c.src r) (c.src dx) (c.src dy) e
    obtain rfl := kpair_unique_l M Z.1 k l
    obtain ⟨q,d⟩ := c.map qx
    obtain rfl := kpair_unique_l M Z.1 k ((c.kpair a (by decide) d dx dy).mp k)
    exact d
  apply Z.1.eq_of_same_members
  intro p
  refine ⟨fun m => (c.mem (point p m) r).mp m,?_⟩
  intro m
  obtain ⟨q,n,d⟩ := c.pre r m
  exact c.val (point q n) d ▸ n

end InfinitaryCombinatorics.Jensen.Morass
