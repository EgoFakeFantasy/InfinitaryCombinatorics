import MorassSegmentTable

/-! # Cancellation in the comparison table

Cut both graphs at the shared value before cancelling. The incoming
maps can end at different labels above this point.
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

theoremₛ Segment_d.value (s : Segment_d (pairs Z) ω i x j y f)
    (ab : Rd_entry_d a b f) (ac : Rd_entry_d a c f) : b = c := by
  obtain ⟨_,_,_,_,_,_,p,_⟩ := s
  exact p.eq ab ac

theoremₛ Segment_d.bounds (s : Segment_d (pairs Z) ω i x j y f)
    (ab : Rd_entry_d a b f) : (a = x ∨ M.mem a x) ∧ (b = y ∨ M.mem b y) := by
  obtain ⟨_,_,_,_,sx,sy,p,_⟩ := s
  exact ⟨pred_cases Z sx (p.fn.bound_l ab).1,pred_cases Z sy (p.fn.bound_l ab).2⟩

namespace SegmentTable_d
variable (tab : SegmentTable_d (pairs Z) ω κ θ B G) (rows : NodeRows Z κ θ B)
include tab rows

theoremₛ restrict (m : Recorded_d G i j f) (ab : Rd_entry_d a b f) :
    Rd_entry_d i a B ∧ Node_d κ θ B j b ∧
    ∃ r, Segment_d (pairs Z) ω i a j b r ∧ ∀ t v, Rd_entry_d t v r → Rd_entry_d t v f := by
  obtain ⟨_,x,y,e,d,s⟩ := (tab _ _ _).mp m
  obtain ⟨u,v⟩ := s.bounds ab
  refine ⟨?_,?_,s.cut ab⟩
  · rcases u with rfl|l
    · exact e
    exact (rows.rows.1 _ _ e).2 _ l
  rcases v with rfl|l
  · exact d
  exact rows.down d l

theoremₛ branching (hw : M.IsOmega ω) (o : M.IsOrdinal h) : Branching_d G h := by
  intro i ih j jh ij f g x y z m n xz yz
  obtain ⟨b,_,f',s,u⟩ := tab.restrict rows m xz
  obtain ⟨d,_,g',t,v⟩ := tab.restrict rows n yz
  obtain ⟨r,a,w⟩ := s.cancel t hw ((o.mem jh).transitive _ ij)
  refine ⟨r,(tab _ _ _).mpr ⟨ij,x,y,b,.inr d,a⟩,a.endpoint,?_⟩
  intro l lx k lk
  obtain ⟨c,cy,lc⟩ := a.get lx
  obtain ⟨z',_,e⟩ := t.get cy
  obtain ⟨_,_,_,_,_,q⟩ := (tab _ _ _).mp m
  obtain rfl := q.value (u _ _ (w _ _ _ lc e)) lk
  exact ⟨c,lc,v _ _ e⟩

theoremₛ prepared (hw : M.IsOmega ω) (o : M.IsOrdinal h)
    (layout : Addresses_d D h S) (real : RealizesBelow_d G D h S)
    (all : ∀ i, M.mem i h → ∀ x, Rd_entry_d i x B → ∃ k a, Located_d S i x k a) :
    Prepared_d G D h S := by
  refine ⟨layout,tab.branching rows hw o,real,?_⟩
  rintro i ih x y ⟨f,m,e⟩
  exact all _ ih _ (tab.restrict rows m e).1

omit rows in
theoremₛ node_line (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal h)
    (o : M.IsOrdinal u) (ne : ∃ y, M.mem y u)
    (all : ∀ y, M.mem y u → Node_d κ θ B h y ∧ Frequent_d (pairs Z) ω B h y) :
    NodeLine_d G h u := by
  refine ⟨o,ne,?_⟩
  intro y yu
  obtain ⟨n,b⟩ := all _ yu
  constructor
  · intro l lh
    obtain ⟨i,ih,li,x,f,m,s⟩ := b l lh
    exact ⟨i,ih,li,x,f,(tab _ _ _).mpr ⟨ih,x,y,m,n,s⟩,s.endpoint⟩
  intro t ty
  obtain ⟨l,lh⟩ := lim.2.1
  obtain ⟨i,ih,_,x,f,m,s,a,ax,e⟩ := b.cover hw lim.1 lh ty
  exact ⟨i,ih,f,x,a,(tab _ _ _).mpr ⟨ih,x,y,m,n,s⟩,s.endpoint,ax,e⟩

end SegmentTable_d

end InfinitaryCombinatorics.Jensen.Morass
