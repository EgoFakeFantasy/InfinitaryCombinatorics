import ScheduleAnswers

/-! # Projecting the keys of a cut

Keys can be compared before any output is known. They identify
the entire target schedule with the supported part of the source
schedule. Thus cutting the source first gives an initial segment
on the target. -/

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

set_predicate Aligned_d / aligned_m (j e f) in M :=
  ⟪∃ n p q, Key_d(e,p,n) ∧ Key_d(f,q,n) ∧ Copies_d(j,p,q)⟫

theoremₛ Twin_d.aligned (h : Twin_d j e f) : Aligned_d j e f := by
  obtain ⟨_,_,_,_,_,k,l,c,_⟩ := h
  exact ⟨_,_,_,⟨_,k⟩,⟨_,l⟩,c⟩

theoremₛ Aligned_d.on (h : Aligned_d j e f) (g : Mc_iso_d X V j) : On_d e X := by
  obtain ⟨n,p,_,⟨q,r⟩,_,cp⟩ := h
  exact ⟨p,q,⟨n,r⟩,cp.left g⟩

structure Route (Z : M.Models ZF) (ω U L X V N j E W F R : M.Domain) : Prop
    extends Chart Z ω U L X V N j where
  srcJobs : Agenda_d (pairs Z) ω U L E
  dstJobs : Agenda_d (pairs Z) ω V N F
  srcOrd : Priority_d L E W
  dstOrd : Priority_d N F R

namespace Route

variable (h : Route Z ω U L X V N j E W F R)
include h

theoremₛ leftGrid : Grid Z ω U E := h.srcJobs.grid h.hw h.well

theoremₛ rightGrid : Grid Z ω V F := h.dstJobs.grid h.hw h.dst

theoremₛ leftOrder : Order W E := h.leftGrid.order h.hw h.well h.srcOrd

theoremₛ rightOrder : Order R F := h.rightGrid.order h.hw h.dst h.dstOrd

theoremₛ push (ee : M.mem e E) (on : On_d e X) :
    ∃ f, M.mem f F ∧ Aligned_d j e f := by
  obtain ⟨p,q,⟨n,r⟩,px⟩ := on
  have k : Key_d e p n := ⟨q,r⟩
  obtain ⟨fp,_,nw⟩ := h.leftGrid.read ee k
  obtain ⟨p',cp⟩ := copy_ex Z h.iso px
  obtain ⟨f,ff,u⟩ := h.rightGrid.ex nw (cp.finite Z h.hw h.iso fp) (cp.right h.iso)
  exact ⟨f,ff,n,p,p',k,u,cp⟩

theoremₛ pullKey (ff : M.mem f F) : ∃ e, M.mem e E ∧ Aligned_d j e f := by
  obtain ⟨q,n,k⟩ := h.rightGrid.key ff
  obtain ⟨fq,qv,nw⟩ := h.rightGrid.read ff k
  obtain ⟨p,cp⟩ := copy_back Z h.iso qv
  obtain ⟨e,ee,u⟩ := h.leftGrid.ex nw (cp.finite_back Z h.hw h.iso fq)
    (sub_comp (cp.left h.iso) h.sub)
  exact ⟨e,ee,n,p,q,u,k,cp⟩

theoremₛ unique (ff : M.mem f F) (gf : M.mem a F)
    (b : Aligned_d j e f) (c : Aligned_d j e a) : f = a := by
  obtain ⟨_,_,_,k,t,cp⟩ := b
  obtain ⟨_,_,_,k',t',cp'⟩ := c
  obtain ⟨rfl,rfl⟩ := k.unique k'
  obtain rfl := cp.unique Z h.iso cp'
  exact h.rightGrid.uniq ff gf t t'

theoremₛ inc (ee : M.mem e E) (ae : M.mem a E) (ff : M.mem f F) (bf : M.mem b F)
    (k : Aligned_d j e f) (v : Aligned_d j a b) (l : Rd_entry_d e a W) : Rd_entry_d f b R := by
  obtain ⟨_,_,_,u,t,cp⟩ := k
  obtain ⟨_,_,_,u',t',cp'⟩ := v
  exact (h.dstOrd.test ff bf t t').mpr (((h.srcOrd.test ee ae u u').mp l).imp_right
    fun p => ⟨p.1,Copies_d.less h.iso h.rel cp cp' p.2⟩)

theoremₛ cmp (ee : M.mem e E) (ae : M.mem a E) (ff : M.mem f F) (bf : M.mem b F)
    (k : Aligned_d j e f) (v : Aligned_d j a b) : Rd_entry_d e a W ↔ Rd_entry_d f b R := by
  refine ⟨h.inc ee ae ff bf k v,fun l => ?_⟩
  rcases h.leftOrder.cmp ee ae with rfl|lt|gt
  · obtain rfl := h.unique ff bf k v
    exact (h.rightOrder.irr _ ff l).elim
  · exact lt
  exact (h.rightOrder.asymm ff bf l (h.inc ae ee bf ff v k gt)).elim

theoremₛ twin (seg : Seg_d W E s) (cl : Shut_d s X) (es : M.mem e s)
    (ff : M.mem f F) (g : Aligned_d j e f) : Twin_d j e f := by
  obtain ⟨n,p,p',⟨q,k⟩,⟨q',k'⟩,cp⟩ := g
  have pre := h.srcJobs.prepared h.hw h.well h.sub h.srcOrd seg cl es
    (show Key_d e p n from ⟨_,k⟩)
  exact h.toChart.twin pre cp (cl e es p q ⟨n,k⟩ (cp.left h.iso)) k k'
    (h.srcJobs.read (seg.1 _ es) k) (h.dstJobs.read ff k')

theoremₛ sync (seg : Seg_d W E s) (cl : Shut_d s X) :
    ∃ t, Seg_d R F t ∧ Sync X V j W s R t := by
  obtainₛ t, r := ⟪f ∈ F | ∃ e ∈ s, Aligned_d(j,e,f)⟫
  have tf : M.MemberSubset t F := fun _ a => ((r _).mp a).1
  refine ⟨t,⟨tf,?_⟩,⟨?_,?_⟩,h.iso,h.leftOrder.sub seg.1,h.rightOrder.sub tf,?_⟩
  · intro f ft b bf l
    obtain ⟨ff,e,es,k⟩ := (r f).mp ft
    obtain ⟨a,ae,v⟩ := h.pullKey bf
    have lt := (h.cmp ae (seg.1 _ es) bf ff v k).mpr l
    exact (r b).mpr ⟨bf,a,seg.2 e es a ae lt,v⟩
  · intro e es a
    obtain ⟨f,ff,k⟩ := h.push (seg.1 _ es) a
    exact ⟨f,(r _).mpr ⟨ff,e,es,k⟩,h.twin seg cl es ff k⟩
  · intro f ft
    obtain ⟨ff,e,es,k⟩ := (r f).mp ft
    exact ⟨e,es,h.twin seg cl es ff k⟩
  exact fun {_ _ _ _} a b c d k l =>
    h.cmp (seg.1 _ a) (seg.1 _ b) (tf _ c) (tf _ d) k.aligned l.aligned

theoremₛ full (cl : Shut_d E X) : Match X j E F := by
  have seg := Seg_d.refl W E
  constructor
  · intro e ee on
    obtain ⟨f,ff,k⟩ := h.push ee on
    exact ⟨f,ff,h.twin seg cl ee ff k⟩
  intro f ff
  obtain ⟨e,ee,k⟩ := h.pullKey ff
  exact ⟨e,ee,h.twin seg cl ee ff k⟩

end Route


end InfinitaryCombinatorics.Jensen.Fine
