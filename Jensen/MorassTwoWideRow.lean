import MorassTwoCopyBlock

/-! # Making a sufficiently wide intermediate row

Extend through the proper stages and take a prefix above the target
ordinal. The two width bounds are entirely internal to the model.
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

theoremₛ Tower_d.wide_row (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (ak : M.mem α κ) (ia : M.mem i a) (ci : Cell_d D i u A) :
    ∃ E K T L k b j v B r, M.mem h k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U h E T ∧ M.mem i j ∧ M.mem j b ∧ Cell_d E j v B ∧ TailSpace_d u α v r := by
  have st := src.upper base.ord
  have in' := st.low.down src.2.1.predecessor_mem ia
  obtain ⟨δ,r,dk,t⟩ := tail_space base (src.2.2.2.1 _ in' _ _ ci)
    (st.low.row in' ci).2.1 ak
  obtain ⟨j,jk,aj,dj⟩ := Morass.higher Z base.lim src.1 dk
  obtain ⟨k,kk,jl⟩ := base.lim.2.2 _ jk
  obtain ⟨E,T,p,q,_⟩ := src.extend_all base κ
  have e := p.tower base.ord kk
  obtain ⟨b,_,cb⟩ := e.last
  obtain ⟨K,L,d,sp⟩ := e.top cb
  have low := (d.upper base.ord).low
  have kb := sp.dominates Z d.2.2.2.2.1 d.2.2.2.2.2.2.1 d.2.2.2.2.2.1.predecessor_mem cb
  have jb := kb.below (base.ord.mem d.1) jl
  have jK := low.down d.2.1.predecessor_mem jb
  obtain ⟨v,B,c⟩ := low.cell jK
  have dv := (row_dominates_index low jK c).below (low.row jK c).1 dj
  obtain ⟨_,u'⟩ := src.2.2.2.2.2.2.2.1
  have ha := st.spans.dominates Z st.ord st.stages src.2.2.2.2.2.1.predecessor_mem u'
  have hj := ha.inside (base.ord.mem jk) aj
  exact ⟨E,K,T,L,k,b,j,v,B,r,(base.ord.mem kk).transitive _ jl _ hj,d,q,
    (base.ord.mem jk).transitive _ aj _ ia,jb,c,t.1.enlarge ((low.row jK c).1.transitive _ dv),t.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
