import MorassTwoWidthMargin

/-! # The moving fork leaves a straight tail

Every point at or above the old width in a successor row is
supplied by the moving branch. A later pending input lies above
the one chosen for the current move.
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

theoremₛ shift_above_width (st : Stage Z D N) (rn : M.mem r N)
    (ra : M.SuccessorOf r a) (c : Cell_d D a u A) (pu : M.mem p u)
    (m : Map_d D a r f) (fix : Fixed_d p f) (move : Rd_entry_d p u f) :
    Straight_d f u := by
  obtain ⟨_,_,d⟩ := st.cell rn
  have idx : SplitIndex_d D a r u p := ⟨pu,f,u,m,fix,move,KP.mem_irrefl_d (ZF.modelsKP Z) u⟩
  obtain ⟨_,_,b⟩ := idx.branches st rn ra c d
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases b.only _ m with e|e
  · subst f
    exact (ir _ (st.value rn m (b.fix _ pu) move ▸ pu)).elim
  subst f
  intro x y z xy uz zy
  have zv := b.shift.ob.transitive _ (b.shift.arr.fn.bound_l xy).2 _ zy
  exact b.shift.onto _ zv (fun zu => ir _ (b.shift.oa.transitive _ zu _ uz))

theoremₛ Pushed_d.gains (push : Pushed_d s t q u) (h : NextGap_d X s q)
    (st : Stage Z D N) (in' : M.mem i N) (labels : EntranceLabels_d D i X) :
    Gains_d X s t := by
  refine ⟨fun x e => (push.2.2.2 x).mpr (.inl e),?_⟩
  intro x d
  obtain ⟨_,_,c⟩ := st.cell in'
  have eq := d.unique h Z (st.row in' c).1 (st.point in' c (labels _ d.1.1))
    (st.point in' c (labels _ h.1.1))
  exact (push.2.2.2 _).mpr (.inr eq)

theoremₛ shift_tail_growing (st : Stage Z D N) (bn : M.mem b N)
    (src : Map_d D i a s) (dst : Map_d D i b t)
    (labels : EntranceLabels_d D i X) (first : NextGap_d X s q)
    (ra : M.SuccessorOf r a) (rb : M.mem r b) (ca : Cell_d D a u A)
    (qp : Rd_entry_d q p s) (m : Map_d D a r f) (fix : Fixed_d p f)
    (move : Rd_entry_d p u f) (leg : Map_d D a b f) (pr : Product_d s f t)
    (push : Pushed_d s t q u) : GrowingMap D i X a b s t f := by
  have an' := st.down bn leg.1
  have in' := st.down an' src.1
  have gain := push.gains first st in' labels
  obtain ⟨_,_,ci⟩ := st.cell in'
  have ow := (st.row in' ci).1
  have qw := st.point in' ci (labels _ first.1.1)
  refine ⟨src,dst,leg,pr,gain,bounded_before_row st bn rb m,?_,?_⟩
  · intro x y d xy
    obtain rfl := first.unique d Z ow qw (st.point in' ci (labels _ d.1.1))
    obtain rfl := st.value an' src qp xy
    exact fix
  intro x y pend xy
  have qx := gain.strict first pend Z ow qw (st.point in' ci (labels _ pend.1))
  have uy := (st.strict bn dst push.1 xy).mp qx
  have pu := st.point an' ca (st.bounds an' src qp).2
  have clear := shift_above_width st (st.down bn rb) ra ca pu m fix move
  intro l v z lv yz zv
  obtain ⟨_,_,c⟩ := st.cell bn
  have zv' := (st.row bn c).1.transitive _ (st.point bn c (st.bounds bn leg lv).2) _ zv
  exact clear _ _ _ lv (((st.row bn c).1.mem zv').transitive _ yz _ uy) zv

end InfinitaryCombinatorics.Jensen.MorassTwo
