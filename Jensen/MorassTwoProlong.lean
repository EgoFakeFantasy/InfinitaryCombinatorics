import MorassTwoTowerStep

/-! # Taking a direct limit of upper rows

A prolongation changes only the image of the last level. All point
values and all images of lower arrows remain the same graph entries.
This is stronger at the endpoint than equality on strict initial
segments.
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


set_predicate Prolong_d / morassTwoProlong_m (D a f g) in M :=
  ⟪(∀ j ∈ a, ∀ y, Level_d(f,j,y) → Level_d(g,j,y)) ∧
    (∀ j x y, Le_d(j,a) → Label_d(D,j,x) → Point_d(f,j,x,y) → Point_d(g,j,x,y)) ∧
    ∀ i j e t, Le_d(j,a) → Leg_d(D,i,j,e) → Image_d(f,i,j,e,t) → Image_d(g,i,j,e,t)⟫

set_predicate Inclusion_d / morassTwoInclusion_m (D a b f) in M :=
  ⟪Embedding_d(D,a,b,f) ∧ (∀ j ∈ a, Level_d(f,j,j)) ∧
    (∀ j x, Le_d(j,a) → Label_d(D,j,x) → Point_d(f,j,x,x)) ∧
    ∀ i j e, Le_d(j,a) → Leg_d(D,i,j,e) → Image_d(f,i,j,e,e)⟫

theoremₛ Prolong_d.chain (p : Prolong_d D a f g) (q : Prolong_d D a g h) :
    Prolong_d D a f h :=
  ⟨fun j l y m => q.1 _ l _ (p.1 j l y m),
    fun _ _ _ l s t => q.2.1 _ _ _ l s (p.2.1 _ _ _ l s t),
    fun _ _ _ _ l s t => q.2.2 _ _ _ _ l s (p.2.2 _ _ _ _ l s t)⟩

theoremₛ Prolong_d.back (p : Prolong_d D a f g)
    (ef : Embedding_d D a b f) (eg : Embedding_d D a c g)
    (oa : M.IsOrdinal a) : Prolong_d D a g f := by
  refine ⟨?_,?_,?_⟩
  · intro j ja y t'
    obtain ⟨_,_,m,_⟩ := ef.fn.level (.inr ja)
    exact eg.level_eq (.inr ja) (p.1 _ ja _ m) t' ▸ m
  · intro j x y ja lab s
    obtain ⟨_,_,l,_⟩ := ef.fn.level ja
    obtain ⟨_,_,r,_⟩ := ef.fn.point ja l lab
    exact eg.point_eq ja lab (p.2.1 _ _ _ ja lab r) s ▸ r
  intro i j e t' ja leg h
  have ia : Le_d i a := .inr (ja.below oa leg.1)
  obtain ⟨_,_,u,_⟩ := ef.fn.level ia
  obtain ⟨_,_,v,_⟩ := ef.fn.level ja
  obtain ⟨_,_,l,_⟩ := ef.fn.image ja u v leg
  obtain ⟨_,_,u',_⟩ := eg.fn.level ia
  obtain ⟨_,_,v',_⟩ := eg.fn.level ja
  exact eg.image_eq ja leg u' v' (p.2.2 _ _ _ _ ja leg l) h ▸ l

theoremₛ Prolong_d.left (p : Prolong_d D a f g) (h : Left_d D a b e f)
    (l : Leg_d D a c e) : Left_d D a c e g :=
  ⟨l,⟨fun j m => p.1 j m _ (h.2.1.1 j m),
      fun j m x lab => p.2.1 j x _ (.inr m) lab (h.2.1.2.1 j m x lab),
      fun j m i r e' => p.2.2 i j r _ (.inr m) e' (h.2.1.2.2 j m i r e')⟩,
    fun x y lab xy => p.2.1 _ x y (.inl rfl) lab (h.2.2 x y lab xy)⟩

theoremₛ Prolong_d.post (p : Prolong_d D b g g') (q : Prolong_d D a h h')
    (ef : Embedding_d D a b f) (v : Vertical_d D a f g h)
    (eg : Embedding_d D b c g) (eg' : Embedding_d D b d g')
    (eh' : Embedding_d D a d h') (ob : M.IsOrdinal b) :
    Vertical_d D a f g' h' := by
  have back := p.back eg eg' ob
  refine ⟨?_,?_,?_⟩
  · intro i x y ia ix xy
    rcases ia with rfl|ia
    · obtain rfl := ef.level_eq (.inl rfl) ef.2.1.1 ix
      exact eg'.level_eq (.inl rfl) eg'.2.1.1 xy ▸ eh'.2.1.1
    exact q.1 _ ia _ (v.1 _ _ _ (.inr ia) ix (back.1 _ (ef.lt ia ix) _ xy))
  · intro i j x y z ia lab ij xy yz
    exact q.2.1 _ _ _ ia lab (v.2.1 _ _ _ _ _ ia lab ij xy
      (back.2.1 _ _ _ (ef.le ia ij) (ef.label ia ij lab xy) yz))
  intro i j u w e r t' ja l iu jw er rt
  exact q.2.2 _ _ _ _ ja l (v.2.2 _ _ _ _ _ _ _ ja l iu jw er
    (back.2.2 _ _ _ _ (ef.le ja jw) (ef.leg ja iu jw l er) rt))

theoremₛ Inclusion_d.prolong (r : Inclusion_d D b c g) (p : Embedding_d D a b f)
    (v : Vertical_d D a f g h) (oa : M.IsOrdinal a) : Prolong_d D a f h := by
  refine ⟨?_,?_,?_⟩
  · intro j ja y e
    exact v.1 _ _ _ (.inr ja) e (r.2.1 y (p.lt ja e))
  · intro j x y ja lab q
    obtain ⟨k,kb,l,_⟩ := p.fn.level ja
    exact v.2.1 _ _ _ _ _ ja lab l q (r.2.2.1 k y kb (p.label ja l lab q))
  intro i j e t' ja leg q
  have ia : Le_d i a := .inr (ja.below oa leg.1)
  obtain ⟨_,_,l,_⟩ := p.fn.level ia
  obtain ⟨_,kb,m,_⟩ := p.fn.level ja
  exact v.2.2 _ _ _ _ _ _ _ ja leg l m q (r.2.2.2 _ _ _ kb (p.leg ja l m leg q))

theoremₛ Prolong_d.vertical (p : Prolong_d D a f h) (r : Inclusion_d D b c g)
    (e : Embedding_d D a b f) (s : Embedding_d D a c h)
    (ob : M.IsOrdinal b) : Vertical_d D a f g h := by
  refine ⟨?_,?_,?_⟩
  · intro j x y ja jx xy
    rcases ja with rfl|ja
    · obtain rfl := e.level_eq (.inl rfl) e.2.1.1 jx
      exact r.1.level_eq (.inl rfl) r.1.2.1.1 xy ▸ s.2.1.1
    have xb := e.lt ja jx
    exact r.1.level_eq (.inr xb) (r.2.1 _ xb) xy ▸ p.1 j ja x jx
  · intro i j x y z l lab ij xy yz
    have jb := e.le l ij
    have h := e.label l ij lab xy
    exact r.1.point_eq jb h (r.2.2.1 _ _ jb h) yz ▸ p.2.1 _ _ _ l lab xy
  intro i j u v d m n l leg iu jv dm mn
  have vb := e.le l jv
  have e' := e.leg l iu jv leg dm
  obtain ⟨_,_,lu,_⟩ := r.1.fn.level (.inr (vb.below ob e'.1))
  obtain ⟨_,_,lv,_⟩ := r.1.fn.level vb
  exact r.1.image_eq vb e' lu lv (r.2.2.2 _ _ _ vb e') mn ▸ p.2.2 _ _ _ _ l leg dm

theoremₛ Left_d.inclusion (h : Left_d D a b e m) (r : Embedding_d D a b m)
    (st : Stage Z D N) (bn : M.mem b N)
    (fix : ∀ x, Label_d D a x → Rd_entry_d x x e) : Inclusion_d D a b m := by
  have ah := st.down bn h.1.1
  have points : ∀ j x, Le_d j a → Label_d D j x → Point_d m j x x := by
    rintro j x (rfl|ja) lab
    · exact h.2.2 _ _ lab (fix _ lab)
    exact h.2.1.2.1 _ ja _ lab
  refine ⟨r,h.2.1.1,points,?_⟩
  intro i j f ja leg
  rcases ja with rfl|ja
  · have ii := h.2.1.1 _ leg.1
    obtain ⟨g,ng,p,_⟩ := r.fn.image (.inl rfl) ii r.2.1.1 leg
    obtain ⟨_,_,ci⟩ := st.cell (st.down ah leg.1)
    obtain ⟨_,_,ca⟩ := st.cell ah
    obtain ⟨_,_,cb⟩ := st.cell bn
    have eq := graph_eq Z (st.arrow ah ci ca leg).fn (st.arrow bn ci cb ng).fn
      (fun x y z xy xz => by
        obtain ⟨u,v⟩ := st.bounds ah leg xy
        exact st.value bn ng (r.2.2.2 _ _ _ _ _ _ _ _ (.inl rfl) leg xy p
          (points _ _ (.inr leg.1) u) (points _ _ (.inl rfl) v)) xz)
    exact eq.symm ▸ p
  exact h.2.1.2.2 _ ja _ _ leg

end InfinitaryCombinatorics.Jensen.MorassTwo
