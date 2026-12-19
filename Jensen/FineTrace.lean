import FineAgreement

/-! # Coherence under condensation

At a proper accumulation point take the cap at its first index.
Given a condensation of this single closed set, the induced driver
has exactly the required trace. The conclusion holds for any other
choice of steering data at the same location and generating parameter. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

variable {Z : M.Models ZF}

theoremₛ Index.cap (H : Driver Z ω U B W u β p q b a)
    (h : Index U B W u β p q b a d e) :
    ∃ s X, Earlier_d W u s ∧ Rise_d U B W u p q e s ∧ First_d B s β p b d ∧
      Hull_d U B s d p p X ∧ (∀ z, M.mem z β → M.mem z X → M.mem z d) ∧
      (M.mem β U → M.mem β X) := by
  obtain ⟨s,r,f⟩ := h.val
  have old := r.small Z H.ord (H.small _ h.keep.1)
  obtain ⟨X,k⟩ := (H.toBasis.cut old.1.1).hull (H.iu f.1) H.pu H.pu
  exact ⟨s,X,old,r,f,k,k.fix_iff.mp f.2.2.1,fun bu => h.keep.2.2.1 bu X ⟨s,d,r,f,k⟩⟩

theoremₛ Index.window (H : Driver Z ω U B W u β p q b a)
    (h : Index U B W u β p q b a d e) (dl : M.IsLimitOrdinal d)
    (rise : Rise_d U B W u p q e s) (hull : Hull_d U B s d p p X)
    (tr : M.TransitiveSet U) (dst : Basis Z ω V D R t) (tv : M.TransitiveSet V)
    (sy : Sync X V j W s R t)
    (base : ∀ {Y T}, Copies_d j Y T → (Shut_d B Y ↔ Shut_d D T))
    (pull : ∀ x y, Rd_entry_d x y j → M.IsOrdinal y → M.IsOrdinal x) :
    ∃ m, Window Z ω U B W u β p q b a e d s X V D R t m j := by
  obtain ⟨m,cp⟩ := copy_ex Z sy.iso hull.2.1.2.1
  obtain ⟨r,f,g⟩ := h.val
  obtain rfl := f.unique Z rise
  have cc : Condensed Z ω U B W r β p X d V D R t m j :=
    ⟨H.toBasis.cut (rise.seg H.ord).1,dst,dl,H.bl.1.transitive _ g.1,hull,
      hull.fix_iff.mp g.2.2.1,sy,base,tv,cp⟩
  exact ⟨m,H,h,rise,cc,cc.mark_iff H.bl.1 tr pull
    (fun bu => h.keep.2.2.1 bu X ⟨r,d,rise,g,hull⟩)⟩

theoremₛ Window.trace (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (src : Row_d U B W u β p q b a C) (dst : Row_d V D R t d m q b e A) :
    Trace C d A := by
  intro x
  constructor
  · intro xa
    obtain ⟨i,k,v⟩ := (dst x).mp xa
    exact ⟨(src x).mpr ⟨i,(h.keep_iff k.1).mpr k,(h.value_iff k.1).mpr v⟩,v.mem⟩
  · rintro ⟨xc,xd⟩
    obtain ⟨i,k,v⟩ := (src x).mp xc
    have ie := v.strict h.drv.toCritical h.drv.al.1 k.1 h.idx.keep.1 h.idx.val xd
    exact (dst x).mpr ⟨i,(h.keep_iff ie).mp k,h.value ie v⟩

theoremₛ Window.coherent (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (src : Row_d U B W u β p q b a C)
    (other : Driver Z ω V D R t d m n c l) (dst : Row_d V D R t d m n c l A) :
    Trace C d A := by
  obtain rfl := h.threshold.unique Z h.cc.dl.1 other.th
  obtain ⟨rfl,rfl⟩ := h.guide.unique h.critical other.guide
  exact h.trace src dst

theoremₛ Window.trace_exists (h : Window Z ω U B W u β p q b a e d s X V D R t m j)
    (src : Row_d U B W u β p q b a C) :
    ∃ A, Trace C d A ∧ Row_d V D R t d m q b e A ∧ ClubIn A d ∧ Short e A := by
  obtain ⟨A,dst⟩ := row_ex Z V D R t d m q b e
  exact ⟨A,h.trace src dst,dst,dst.club h.lower,dst.short h.lower.toApproach⟩

end InfinitaryCombinatorics.Jensen.Fine
