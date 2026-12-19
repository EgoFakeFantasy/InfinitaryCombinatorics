import CondenseOrder

/-! # Closed subsets under the extended map

Intersecting the subsets with the two old levels gives copies under
the old map. Taking the span of names gives copies under the new map.
These two facts transfer the entire base closure criterion. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

namespace Extension
variable (h : Extension Z ω U L X V N j P Q Y)
include h

theoremₛ slices (r : ∀ w v, Rd_entry_d w v F ↔ Sends_d U V j w v)
    (cp : Copies_d F p q) (a : Slice_d p U s) (b : Slice_d q V t) :
    Copies_d j s t := by
  constructor
  · intro w ws
    obtain ⟨v,vq,e⟩ := cp.1 _ (a.left _ ws)
    have f := h.left ((r _ _).mp e) (a.right _ ws)
    exact ⟨v,(b _).mpr ⟨vq,h.tar f⟩,f⟩
  intro v vt
  obtain ⟨w,wp,e⟩ := cp.2 _ (b.left _ vt)
  have f := h.right ((r _ _).mp e) (b.right _ vt)
  exact ⟨w,(a _).mpr ⟨wp,h.sub _ (h.src f)⟩,f⟩

theoremₛ below (r : ∀ w v, Rd_entry_d w v F ↔ Sends_d U V j w v)
    (cp : Copies_d F p q) : M.MemberSubset p U ↔ M.MemberSubset q V := by
  constructor
  · intro pu v vq
    obtain ⟨w,wp,e⟩ := cp.2 _ vq
    exact (h.earlier ((r _ _).mp e)).mp (pu w wp)
  intro qv w wp
  obtain ⟨v,vq,e⟩ := cp.1 _ wp
  exact (h.earlier ((r _ _).mp e)).mpr (qv v vq)

omit h in
theoremₛ spans (Z : M.Models ZF) (r : ∀ w v, Rd_entry_d w v F ↔ Sends_d U V j w v)
    (cp : Copies_d j s t) (a : Span_d U s p) (b : Span_d V t q) :
    Copies_d F p q := by
  constructor
  · intro w wp
    obtain ⟨i,im,x,xm,y,ym,d⟩ := (a w).mp wp
    obtain ⟨i',it,e⟩ := cp.1 i im
    obtain ⟨x',xt,f⟩ := cp.1 x xm
    obtain ⟨y',yt,g⟩ := cp.1 y ym
    obtain ⟨v,hv⟩ := draw_ex Z V i' x' y'
    exact ⟨v,(b v).mpr ⟨_,it,_,xt,_,yt,hv⟩,(r w v).mpr ⟨_,_,_,_,_,_,e,f,g,d,hv⟩⟩
  intro v vq
  obtain ⟨i',im,x',xm,y',ym,d⟩ := (b v).mp vq
  obtain ⟨i,it,e⟩ := cp.2 i' im
  obtain ⟨x,xt,f⟩ := cp.2 x' xm
  obtain ⟨y,yt,g⟩ := cp.2 y' ym
  obtain ⟨w,hw⟩ := draw_ex Z U i x y
  exact ⟨w,(a w).mpr ⟨_,it,_,xt,_,yt,hw⟩,(r w v).mpr ⟨_,_,_,_,_,_,e,f,g,hw,d⟩⟩

omit h in
theoremₛ span_iff (Z : M.Models ZF) (iso : Mc_iso_d Y Q F)
    (r : ∀ w v, Rd_entry_d w v F ↔ Sends_d U V j w v)
    (cp : Copies_d F p q) (k : Copies_d j s t) :
    Span_d U s p ↔ Span_d V t q := by
  constructor
  · intro a
    obtain ⟨v,b⟩ := span_ex Z V t
    exact (cp.unique Z iso (spans Z r k a b)).symm ▸ b
  intro b
  obtain ⟨w,a⟩ := span_ex Z U s
  exact (cp.unique_left Z iso (spans Z r k a b)).symm ▸ a

theoremₛ floors (l : Layer_d (pairs Z) ω γ U L) (v : Layer_d (pairs Z) ω δ V N)
    (c : Collapse_d (pairs Z) ω U L X V N j) (iso : Mc_iso_d Y Q F)
    (r : ∀ w v, Rd_entry_d w v F ↔ Sends_d U V j w v)
    (cp : Copies_d F p q) : Floor_d (pairs Z) ω P p ↔ Floor_d (pairs Z) ω Q q := by
  obtain ⟨s,a⟩ := slice_ex Z p U
  obtain ⟨t,b⟩ := slice_ex Z q V
  have k := h.slices r cp a b
  have pp := sub_comp (cp.left iso) (h.span.sub h.source h.sub)
  rw [floor_successor h.hw l h.source pp a,floor_successor h.hw v h.target (cp.right iso) b]
  exact and_congr (c.2.2.2 _ _ k) (or_congr (h.below r cp)
    (and_congr (h.prepared h.prepped k) (span_iff Z iso r cp k)))

theoremₛ extend (l : Layer_d (pairs Z) ω γ U L) (v : Layer_d (pairs Z) ω δ V N)
    (c : Collapse_d (pairs Z) ω U L X V N j) (u : Sorted_d U L P R)
    (w : Sorted_d V N Q S) : ∃ F, Collapse_d (pairs Z) ω P R Y Q S F := by
  obtain ⟨F,iso,r⟩ := h.graph
  refine ⟨F,iso,?_,?_,fun _ _ cp => h.floors l v c iso r cp⟩
  · exact fun _ _ _ _ e f => h.compare u w ((r _ _).mp e) ((r _ _).mp f)
  exact fun _ _ e => h.ordinal (l.stage h.hw) (v.stage h.hw) ((r _ _).mp e)

end Extension

end InfinitaryCombinatorics.Jensen.Fine
