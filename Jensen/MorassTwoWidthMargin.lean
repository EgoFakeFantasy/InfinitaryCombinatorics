import MorassTwoGrowComposition

/-! # A bound for a reset followed by inclusion

When the old upper endpoint has at least two levels, a reset
passes strictly beyond its immediate horizontal successor. The
width of that successor bounds the selected horizontal graph.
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

set_predicate TwoLevels_d / morassTwoTwoLevels_m (a) in M :=
  ⟪∃ x ∈ a, ∃ y, y ∈ x⟫

theoremₛ TwoLevels_d.pass (p : TwoLevels_d a) (o : M.IsOrdinal b) (ab : M.mem a b) :
    TwoLevels_d b := by
  obtain ⟨x,xa,t⟩ := p
  exact ⟨x,o.transitive _ ab _ xa,t⟩

theoremₛ Right_d.space_after (h : Right_d D a b e m) (em : Embedding_d D a b m)
    (Z : M.Models ZF) (ob : M.IsOrdinal b) (z : ∀ x, ¬ M.mem x e)
    (two : TwoLevels_d a) (ra : M.SuccessorOf r a) : M.mem r b := by
  obtain ⟨x,xa,y,yx⟩ := two
  have oa := ob.mem (h.grows em)
  have ex : M.mem e x := by
    rcases oa.compare_eq_l Z.1 h.1 xa with rfl|l|l
    · exact (z _ yx).elim
    · exact l
    exact (z _ l).elim
  obtain ⟨_,_,v,_⟩ := em.fn.level (.inr xa)
  have ax := em.2.1.2.1 _ _ _ _ ex (.inr xa) h.2.2.1.1 v
  have xb := em.lt xa v
  exact (Le_d.succ_le Z ra (KP.successor_isOrdinal (ZF.modelsKP Z) oa ra)
    (ob.mem xb) ax).inside ob xb

theoremₛ width_point (st : Stage Z D N) (bn : M.mem b N) (ab : M.mem a b)
    (ca : Cell_d D a u A) : Pt_d D b u := by
  have ob := st.ord.mem bn
  obtain ⟨r,o,ra⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (ob.mem ab)
  have rb := Le_d.succ_le Z ra o ob ab
  have rn := rb.inside st.ord bn
  obtain ⟨_,_,cr⟩ := st.cell rn
  have uv := grows st rn ra ca cr
  rcases rb with rfl|l
  · exact ⟨_,_,cr,uv⟩
  obtain ⟨_,f,fix⟩ := st.fixed_map (Initial.inclusions st) bn l cr
  exact (st.bounds bn f (fix _ uv)).2

theoremₛ bounded_before_row (st : Stage Z D N) (bn : M.mem b N) (rb : M.mem r b)
    (m : Map_d D a r f) : RangeBound_d D b f := by
  obtain ⟨_,_,c⟩ := st.cell (st.down bn rb)
  exact ⟨_,width_point st bn rb c,fun _ _ e =>
    .inr (st.point (st.down bn rb) c (st.bounds (st.down bn rb) m e).2)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
