import MorassTwoAncestors
import MorassSmallClub

/-! # A common arrow for two paths from some row on

Suppose every sufficiently late row has a counterexample. Close a
limit level under the counterexample relation, using the model's own
club theorem. One common incoming map at that limit then factors
through the purported counterexample, a contradiction. The argument
does not apply at arbitrary countable-cofinality intermediate stages.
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


set_predicate TogetherFrom_d / morassTwoTogetherFrom_m (D p q i) in M :=
  ⟪∀ j x a y b, i ∈ j → rd_entry0_sat_l(i,x,p) → rd_entry0_sat_l(i,a,q) →
    rd_entry0_sat_l(j,y,p) → rd_entry0_sat_l(j,b,q) → Rect_d(D,i,x,a,j,y,b)⟫

namespace TogetherFrom_d

theoremₛ cofinal (base : Base Z ω θ) (d : Diagram_d D θ)
    (hp : Path_d D θ p) (hq : Path_d D θ q) (kt : M.mem k θ) :
    ∃ i, M.mem i θ ∧ M.mem k i ∧ TogetherFrom_d D p q i := by
  let I := pairs Z
  have st : Stage Z D θ := ⟨base.ord,d⟩
  apply Classical.byContradiction
  intro no
  obtainₛ R, _rel, read := ⟪i, j ∈ θ | ¬ k ∈ i ∨
    (i ∈ j ∧ ∃ x a y b, rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(i,a,q) ∧
      rd_entry0_sat_l(j,y,p) ∧ rd_entry0_sat_l(j,b,q) ∧ ¬ Rect_d(D,i,x,a,j,y,b))⟫ using I
  obtain ⟨C,club,closed⟩ := base.closure_points read (by
    intro i it
    by_cases l : M.mem k i
    · apply Classical.byContradiction
      intro h
      apply no
      refine ⟨i,it,l,?_⟩
      intro j x a y b ij ix ia jy jb
      exact Classical.byContradiction fun r => h ⟨j,hp.idx jy,.inr ⟨ij,x,a,y,b,ix,ia,jy,jb,r⟩⟩
    exact ⟨k,kt,.inl l⟩)
  obtain ⟨z,zc,kz⟩ := club.2 _ kt
  obtain ⟨zt,lim,bound⟩ := closed _ zc
  obtain ⟨u,zu⟩ := hp.get zt
  obtain ⟨v,zv⟩ := hq.get zt
  obtain ⟨i,ki,_,_,r⟩ := Ancestors_d.common st zt lim kz (hp.point zu) (hq.point zv)
  have iz := r.left.lt
  obtain ⟨j,jz,t⟩ := bound i iz
  obtain ⟨ij,x,a,y,b,ix,ia,jy,jb,fail⟩ := t.resolve_left (fun h => h ki)
  obtain ⟨_,_,e,f⟩ := st.rect_chain zt ij jz r
  obtain rfl := st.uniq zt r.left (hp.edge iz ix zu)
  obtain rfl := st.uniq zt r.right (hq.edge iz ia zv)
  obtain rfl := st.uniq zt f.left (hp.edge jz jy zu)
  obtain rfl := st.uniq zt f.right (hq.edge jz jb zv)
  exact fail e

theoremₛ symm (r : TogetherFrom_d D p q i) : TogetherFrom_d D q p i := by
  intro j a x b y ij ia ix jb jy
  obtain ⟨f,m,t,u⟩ := r _ _ _ _ _ ij ix ia jy jb
  exact ⟨f,m,u,t⟩

theoremₛ ray (r : TogetherFrom_d D p q i) (ix : Rd_entry_d i x p)
    (ia : Rd_entry_d i a q) (l : M.mem x a) : Ray_d D p q i x a :=
  ⟨ix,ia,l,fun _ _ _ ij => r _ _ _ _ _ ij ix ia⟩

end TogetherFrom_d

theoremₛ compare_paths (base : Base Z ω θ) (d : Diagram_d D θ)
    (hp : Path_d D θ p) (hq : Path_d D θ q) : p = q ∨ Below_d D p q ∨ Below_d D q p := by
  have st : Stage Z D θ := ⟨base.ord,d⟩
  apply Classical.byContradiction
  intro no
  apply no
  apply Or.inl
  apply hp.ext Z hq
  intro k x a kx ka
  obtain ⟨i,it,ki,t⟩ := TogetherFrom_d.cofinal base d hp hq (hp.idx kx)
  obtain ⟨y,iy⟩ := hp.get it
  obtain ⟨b,ib⟩ := hq.get it
  obtain ⟨_,_,c⟩ := st.cell it
  rcases (st.row it c).1.compare_eq_l Z.1 (st.point it c (hp.point iy))
      (st.point it c (hq.point ib)) with rfl|yb|by'
  · exact st.uniq it (hp.edge ki kx iy) (hq.edge ki ka ib)
  · exact (no (.inr (.inl (t.ray iy ib yb).below))).elim
  exact (no (.inr (.inr (t.symm.ray ib iy by').below))).elim

theoremₛ automatic_chain (base : Base Z ω θ) (d : Diagram_d D θ)
    (paths : ∀ p, M.mem p Q → Path_d D θ p)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) Q θ) : Chain_d D θ Q := by
  refine ⟨?_,paths,fun _ m _ n => compare_paths base d (paths _ m) (paths _ n)⟩
  apply Classical.byContradiction
  intro no
  exact big (ZF.exists_inclusionInjection Z (pairs Z) fun _ m => (no ⟨_,m⟩).elim)

end InfinitaryCombinatorics.Jensen.MorassTwo
