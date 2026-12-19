import ScheduleTests

/-! # Decoding the Kuratowski representations

The first phase is sufficient to see the whole of every unordered
pair present in X. Applied twice, this decodes ordered pairs, even
when both coordinates agree. The third and fourth phases recover
an edge with fixed endpoints and one with fixed right endpoint. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

theoremₛ Access.outside (h : Access Z U L X D₀) (lt : 0 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    (zi : M.mem z i) (nx : z ≠ x) (ny : z ≠ y) :
    ∃ w, M.mem w X ∧ M.mem w i ∧ w ≠ x ∧ w ≠ y :=
  h.ternary lt ix xx yx (test0 Z) (h.tr _ (h.sub _ ix) _ zi) ⟨zi,nx,ny⟩

theoremₛ Access.pair (h : Access Z U L X D₀) (lt : 0 < D₀)
    (ix : M.mem i X) (p : Pair_d M i x y) : M.mem x X ∧ M.mem y X := by
  have xi := (p x).mpr (.inl rfl)
  have yi := (p y).mpr (.inr rfl)
  have n : x ≠ i := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP Z) x xi
  obtain ⟨w,wx,wi,_⟩ := h.outside lt ix ix ix xi n n
  have f z (zi : M.mem z i) : M.mem z X := by
    classical
    by_cases e : z = w
    · exact e.symm ▸ wx
    obtain ⟨v,vx,vi,k,_⟩ := h.outside lt ix wx wx zi e e
    have vz : v = z := by
      rcases (p w).mp wi with rfl|rfl <;> rcases (p z).mp zi with rfl|rfl <;>
        rcases (p v).mp vi with rfl|rfl <;> first | rfl | exact (e rfl).elim | exact (k rfl).elim
    exact vz ▸ vx
  exact ⟨f x xi,f y yi⟩

theoremₛ Access.unpack (h : Access Z U L X D₀) (lt : 0 < D₀)
    (ix : M.mem i X) (p : KPair_d M i x y) :
    ∃ s t, M.mem s X ∧ M.mem t X ∧ Pair_d M s x x ∧ Pair_d M t x y ∧ Pair_d M i s t := by
  obtain ⟨s,t,f,g,b⟩ := p
  obtain ⟨sx,tx⟩ := h.pair lt ix b
  exact ⟨s,t,sx,tx,fun z => (f z).trans ⟨Or.inl,fun m => m.elim id id⟩,g,b⟩

theoremₛ Access.kpair (h : Access Z U L X D₀) (lt : 0 < D₀)
    (ix : M.mem i X) (p : KPair_d M i x y) : M.mem x X ∧ M.mem y X := by
  obtain ⟨_,_,_,tx,_,g,_⟩ := h.unpack lt ix p
  exact h.pair lt tx g

theoremₛ Access.triple (h : Access Z U L X D₀) (lt : 0 < D₀)
    (ix : M.mem i X) (p : Rd_triple_d i x y z) : M.mem x X ∧ M.mem y X ∧ M.mem z X := by
  obtain ⟨t,q,r⟩ := p
  obtain ⟨xx,tx⟩ := h.kpair lt ix r
  exact ⟨xx,h.kpair lt tx q⟩

theoremₛ Access.via (h : Access Z U L X D₀) (lt : 1 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (zi : M.mem z i) (xz : M.mem x z) :
    ∃ w, M.mem w X ∧ M.mem w i ∧ M.mem x w :=
  h.ternary lt ix xx ix (test1 Z) (h.tr _ (h.sub _ ix) _ zi) ⟨zi,xz⟩

theoremₛ Access.entry (h : Access Z U L X D₀) (lt : 2 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X) (e : Rd_entry_d x y i) :
    ∃ w, M.mem w X ∧ M.mem w i ∧ KPair_d M w x y := by
  obtain ⟨z,k,zi⟩ := e
  exact h.ternary lt ix xx yx (test2 Z) (h.tr _ (h.sub _ ix) _ zi) ⟨zi,k⟩

theoremₛ Access.right (h : Access Z U L X D₀) (lt : 3 < D₀)
    (ix : M.mem i X) (yx : M.mem y X) (e : Rd_entry_d x y i) :
    ∃ u, M.mem u X ∧ Rd_entry_d u y i := by
  obtain ⟨z,k,zi⟩ := e
  obtain ⟨w,wx,wi,u,p⟩ := h.ternary lt ix yx ix (test3 Z)
    (h.tr _ (h.sub _ ix) _ zi) ⟨zi,x,k⟩
  exact ⟨u,(h.kpair (by omega) wx p).1,w,p,wi⟩

theoremₛ Agenda_d.reads (h : Agenda_d (pairs Z) ω U L E) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (o : Order L U) : Reads U E := by
  rintro X xu cl G y gx yx ⟨x,_,e⟩
  have a := ((h.closed hw o xu).mp cl).all Z hw tr o xu
  exact a.right (by decide) gx yx e

theoremₛ Access.difference (h : Access Z U L X D₀) (lt : 4 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    (zu : M.mem z U) (d : ¬ (M.mem z y ↔ Rd_entry_d z x i)) :
    ∃ w, M.mem w X ∧ ¬ (M.mem w y ↔ Rd_entry_d w x i) :=
  h.ternary lt ix xx yx (test4 Z) zu d

theoremₛ Access.index (h : Access Z U L X D₀) (lt : 5 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    (zx : M.mem z x) (d : Rd_fiber_d i z y) :
    ∃ w, M.mem w X ∧ M.mem w x ∧ Rd_fiber_d i w y :=
  h.ternary lt ix xx yx (test5 Z) (h.tr _ (h.sub _ xx) _ zx) ⟨zx,d⟩

theoremₛ Access.disagree (h : Access Z U L X D₀) (lt : 6 < D₀)
    (ix : M.mem i X) (xx : M.mem x X) (yx : M.mem y X)
    (kx : M.mem k X) (ax : M.mem a X) (bx : M.mem b X)
    (zu : M.mem z U) (d : ¬ (Query_d i x y z ↔ Query_d k a b z)) :
    ∃ w, M.mem w X ∧ ¬ (Query_d i x y w ↔ Query_d k a b w) :=
  h.witness lt ix xx yx kx ax bx (test6 Z) zu d


end InfinitaryCombinatorics.Jensen.Fine
