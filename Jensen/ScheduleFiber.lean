import ScheduleMap

/-! # Fibers and the rudimentary tests

The disagreement test removes false fiber equalities on X.
The next test finds an index realizing a given fiber. This is the
only place where testing a family of fibers requires two levels
of witness selection. -/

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

namespace Chart
variable (h : Chart Z ω U L X V N j)
include h

theoremₛ rightPair (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d w w' j) (g : Rd_entry_d y y' j) :
    (∃ x, KPair_d M w x y) ↔ ∃ x', KPair_d M w' x' y' := by
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨x',f⟩ := h.map (u.kpair lt (h.src e) p).1
    exact ⟨x',(h.kpair u lt e f g).mp p⟩
  rintro ⟨x',p⟩
  obtain ⟨x,f⟩ := h.back (p.mem_l M h.vt (h.tar e)).1
  exact ⟨x,(h.kpair u lt e f g).mpr p⟩

theoremₛ fiber (u : Access Z U L X D₀) (lt : 4 < D₀)
    (f : Rd_entry_d i i' j) (g : Rd_entry_d x x' j) (e : Rd_entry_d y y' j) :
    Rd_fiber_d i x y ↔ Rd_fiber_d i' x' y' := by
  have check {z z'} (r : Rd_entry_d z z' j) :
      (M.mem z y ↔ Rd_entry_d z x i) ↔ (M.mem z' y' ↔ Rd_entry_d z' x' i') :=
    iff_congr (h.mem r e) (h.entry u (by omega) f r g)
  constructor
  · intro p z'
    constructor
    · intro a
      obtain ⟨z,_,r⟩ := h.pre e a
      exact ((check r).mp (p z)).mp a
    intro a
    obtain ⟨z,r⟩ := h.back (rd_entry_transitive_l h.vt (h.tar f) a).1
    exact ((check r).mp (p z)).mpr a
  intro p z
  apply Classical.byContradiction
  intro n
  have zu : M.mem z U := Classical.byContradiction fun a =>
    n ⟨fun zy => (a (h.tr _ (h.sub _ (h.src e)) _ zy)).elim,fun t =>
      (a (rd_entry_transitive_l h.tr (h.sub _ (h.src f)) t).1).elim⟩
  obtain ⟨w,wx,c⟩ := u.difference lt (h.src f) (h.src g) (h.src e) zu n
  obtain ⟨w',r⟩ := h.map wx
  exact c ((check r).mpr (p w'))

theoremₛ fibers (u : Access Z U L X D₀) (lt : 5 < D₀)
    (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j) (r : Rd_entry_d z z' j) :
    Rd_mem_d .fibers x y y z ↔ Rd_mem_d .fibers x' y' y' z' := by
  constructor
  · rintro ⟨a,ay,p⟩
    obtain ⟨b,bx,t,v⟩ := u.index lt (h.src f) (h.src g) (h.src r) ay p
    obtain ⟨b',d⟩ := h.map bx
    exact ⟨b',(h.mem d g).mp t,(h.fiber u (by omega) f d r).mp v⟩
  rintro ⟨a',ay,p⟩
  obtain ⟨a,t,d⟩ := h.pre g ay
  exact ⟨a,t,(h.fiber u (by omega) f d r).mpr p⟩

theoremₛ rangeTest (u : Access Z U L X D₀) (lt : 3 < D₀)
    (f : Rd_entry_d x x' j) (r : Rd_entry_d z z' j) :
    Rd_mem_d .range x y y z ↔ Rd_mem_d .range x' y' y' z' := by
  constructor
  · rintro ⟨a,p⟩
    obtain ⟨b,bx,t⟩ := u.right lt (h.src f) (h.src r) p
    obtain ⟨b',d⟩ := h.map bx
    exact ⟨b',(h.entry u (by omega) f d r).mp t⟩
  rintro ⟨a',p⟩
  obtain ⟨a,d⟩ := h.back (rd_entry_transitive_l h.vt (h.tar f) p).1
  exact ⟨a,(h.entry u (by omega) f d r).mpr p⟩

theoremₛ unionTest (u : Access Z U L X D₀) (lt : 1 < D₀)
    (f : Rd_entry_d x x' j) (r : Rd_entry_d z z' j) :
    Rd_mem_d .union x y y z ↔ Rd_mem_d .union x' y' y' z' := by
  constructor
  · rintro ⟨a,p,c⟩
    obtain ⟨b,bx,t,k⟩ := u.via lt (h.src f) (h.src r) p c
    obtain ⟨b',d⟩ := h.map bx
    exact ⟨b',(h.mem d f).mp t,(h.mem r d).mp k⟩
  rintro ⟨a',p,c⟩
  obtain ⟨a,t,d⟩ := h.pre f p
  exact ⟨a,t,(h.mem r d).mpr c⟩

theoremₛ decode (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d z z' j) (p : KPair_d M z x y) :
    ∃ x' y', Rd_entry_d x x' j ∧ Rd_entry_d y y' j ∧ KPair_d M z' x' y' := by
  obtain ⟨a,b⟩ := u.kpair lt (h.src e) p
  obtain ⟨x',f⟩ := h.map a
  obtain ⟨y',g⟩ := h.map b
  exact ⟨x',y',f,g,(h.kpair u lt e f g).mp p⟩

theoremₛ recode (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d z z' j) (p : KPair_d M z' x' y') :
    ∃ x y, Rd_entry_d x x' j ∧ Rd_entry_d y y' j ∧ KPair_d M z x y := by
  obtain ⟨a,b⟩ := p.mem_l M h.vt (h.tar e)
  obtain ⟨x,f⟩ := h.back a
  obtain ⟨y,g⟩ := h.back b
  exact ⟨x,y,f,g,(h.kpair u lt e f g).mpr p⟩

theoremₛ decode3 (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d z z' j) (p : Rd_triple_d z a b c) :
    ∃ a' b' c', Rd_entry_d a a' j ∧ Rd_entry_d b b' j ∧ Rd_entry_d c c' j ∧
      Rd_triple_d z' a' b' c' := by
  obtain ⟨t,q,r⟩ := p
  obtain ⟨a',t',f,g,m⟩ := h.decode u lt e r
  obtain ⟨b',c',k,l,w⟩ := h.decode u lt g q
  exact ⟨a',b',c',f,k,l,t',w,m⟩

theoremₛ recode3 (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d z z' j) (p : Rd_triple_d z' a' b' c') :
    ∃ a b c, Rd_entry_d a a' j ∧ Rd_entry_d b b' j ∧ Rd_entry_d c c' j ∧
      Rd_triple_d z a b c := by
  obtain ⟨t',q,r⟩ := p
  obtain ⟨a,t,f,g,m⟩ := h.recode u lt e r
  obtain ⟨b,c,k,l,w⟩ := h.recode u lt g q
  exact ⟨a,b,c,f,k,l,t,w,m⟩

end Chart


end InfinitaryCombinatorics.Jensen.Fine
