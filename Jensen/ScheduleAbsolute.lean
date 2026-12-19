import ScheduleFiber

/-! # Absoluteness in phase order

Decode the coordinates of a candidate member of a product or a
permutation, then use the edge test. This completes the finite menu
of queries. A phase can be compared at every visible point as soon
as the strictly preceding phases have run. -/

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

theoremₛ rud (u : Access Z U L X D₀) (lt : 5 < D₀)
    (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j) (r : Rd_entry_d z z' j)
    (d : Fin 10) :
    Rd_mem_d (operation d) x y y z ↔ Rd_mem_d (operation d) x' y' y' z' := by
  have t : 0 < D₀ := by omega
  have w : 2 < D₀ := by omega
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact or_congr (h.eq r f) (h.eq r g)
  · exact and_congr (h.mem r f) (not_congr (h.mem r g))
  · constructor
    · rintro ⟨a,b,p,q,k⟩
      obtain ⟨_,_,i,l,m⟩ := h.decode u t r k
      exact ⟨_,_,(h.mem i f).mp p,(h.mem l g).mp q,m⟩
    rintro ⟨a,b,p,q,k⟩
    obtain ⟨_,_,i,l,m⟩ := h.recode u t r k
    exact ⟨_,_,(h.mem i f).mpr p,(h.mem l g).mpr q,m⟩
  · constructor
    · rintro ⟨a,b,c,p,q,k⟩
      obtain ⟨_,_,_,i,l,m,s⟩ := h.decode3 u t r k
      exact ⟨_,_,_,(h.mem l f).mp p,(h.entry u w g i m).mp q,s⟩
    rintro ⟨a,b,c,p,q,k⟩
    obtain ⟨_,_,_,i,l,m,s⟩ := h.recode3 u t r k
    exact ⟨_,_,_,(h.mem l f).mpr p,(h.entry u w g i m).mpr q,s⟩
  · constructor
    · rintro ⟨a,b,c,p,q,k⟩
      obtain ⟨_,_,_,i,l,m,s⟩ := h.decode3 u t r k
      exact ⟨_,_,_,(h.mem m f).mp p,(h.entry u w g i l).mp q,s⟩
    rintro ⟨a,b,c,p,q,k⟩
    obtain ⟨_,_,_,i,l,m,s⟩ := h.recode3 u t r k
    exact ⟨_,_,_,(h.mem m f).mpr p,(h.entry u w g i l).mpr q,s⟩
  · exact h.unionTest (y := y) (y' := y') u (by omega) f r
  · exact h.rangeTest (y := y) (y' := y') u (by omega) f r
  · constructor
    · rintro ⟨a,b,p,q,m,k⟩
      obtain ⟨_,_,i,l,s⟩ := h.decode u t r k
      exact ⟨_,_,(h.mem i f).mp p,(h.mem l f).mp q,(h.mem i l).mp m,s⟩
    rintro ⟨a,b,p,q,m,k⟩
    obtain ⟨_,_,i,l,s⟩ := h.recode u t r k
    exact ⟨_,_,(h.mem i f).mpr p,(h.mem l f).mpr q,(h.mem i l).mpr m,s⟩
  · exact h.fibers u lt f g r
  exact h.entry u w f r g

theoremₛ query (u : Access Z U L X D₀) (lt : 5 < D₀)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j)
    (g : Rd_entry_d y y' j) (r : Rd_entry_d z z' j) :
    Query_d i x y z ↔ Query_d i' x' y' z' := by
  rw [query_iff,query_iff]
  exact or_congr (and_congr (h.num e 0) (h.mem r f)) (or_congr (h.num e 1)
    (or_congr (and_congr (h.num e 2) (h.ord r)) (exists_congr fun d =>
      and_congr (h.num e _) (h.rud u lt f g r d))))

theoremₛ test (pre : Prepared_d U L X n)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j)
    (r : Rd_entry_d z z' j) : Test_d n i x y k a b z ↔ Test_d n i' x' y' k' a' b' z' := by
  classical
  by_cases active : ∃ d : Nat, d < 7 ∧ Num_d d n
  · obtain ⟨d,lt,t⟩ := active
    have u := pre.access Z h.tr h.well h.sub t
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [test0 Z t,test0 Z t]
      exact and_congr (h.mem r e) (and_congr (not_congr (h.eq r f)) (not_congr (h.eq r g)))
    · rw [test1 Z t,test1 Z t]
      exact and_congr (h.mem r e) (h.mem f r)
    · rw [test2 Z t,test2 Z t]
      exact and_congr (h.mem r e) (h.kpair u (by decide) r f g)
    · rw [test3 Z t,test3 Z t]
      exact and_congr (h.mem r e) (h.rightPair u (by decide) r f)
    · rw [test4 Z t,test4 Z t]
      exact not_congr (iff_congr (h.mem r g) (h.entry u (by decide) e r f))
    · rw [test5 Z t,test5 Z t]
      exact and_congr (h.mem r f) (h.fiber u (by decide) e r g)
    rw [test6 Z t,test6 Z t]
    exact not_congr (iff_congr (h.query u (by decide) e f g r) (h.query u (by decide) l p q r))
  exact ⟨fun t => (active (test_index t)).elim,fun t => (active (test_index t)).elim⟩

theoremₛ pick (pre : Prepared_d U L X n)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j)
    (r : Rd_entry_d z z' j) (u : Pick_d U L n i x y k a b z) :
    Pick_d V N n i' x' y' k' a' b' z' := by
  refine ⟨h.tar r,(h.test pre e f g l p q r).mp u.2.1,fun t' tv a => ?_⟩
  obtain ⟨t,d⟩ := h.back tv
  exact (u.2.2 t (h.sub _ (h.src d)) ((h.test pre e f g l p q d).mpr a)).imp
    (h.eq r d).mp (h.rel _ _ _ _ r d).mp

end Chart


end InfinitaryCombinatorics.Jensen.Fine
