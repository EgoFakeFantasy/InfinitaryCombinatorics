import InfinitaryCombinatorics.Invariants.PairFusion
import InfinitaryCombinatorics.Invariants.PairColors
import InfinitaryCombinatorics.Invariants.RightSequence

/-!
# Interpolation below the tower number

Work on infinite supports throughout. In the asymmetric case assign
the c(i,j)-th right endpoint to the edge ij. If no vertex value
interpolates, each overshoots some right endpoint. A constant fibre
contains an edge whose label is below both values, a contradiction.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
  {N : ℕ → ℕ} {s : Set ℕ} {κ : Cardinal.{0}}

omit [LinearOrder I] [WellFoundedLT I] [Nonempty I] in
private theorem pairs_small (hi : #I < towerNumber) (inf : ℵ₀ ≤ #I) :
    #(I × I) < towerNumber := by
  rwa [mk_prod,lift_id,Cardinal.mul_eq_self inf]

theorem asymmetric (hi : #I < towerNumber)
    (sm : ∀ i : I, #(Iio i) < pseudoIntersectionNumber)
    (hs : s.Infinite) (a r : I → Path N)
    (lt : ∀ i j, i < j → ∀ᶠ n in along s, a i n < a j n)
    (cross : ∀ i j, ∀ᶠ n in along s, a i n ≤ r j n)
    (hk : ℵ₀ ≤ κ) (small : κ < #I) (e : κ.ord.ToType → I)
    (co : ∀ i, ∃ j, ∀ᶠ n in along s, r (e j) n ≤ r i n)
    (down : ∀ i j, i ≤ j → ∀ᶠ n in along s, r (e j) n ≤ r (e i) n) :
    Interpolates s a r := by
  obtain ⟨c,colors⟩ := pair_colors hk small
  obtain ⟨t,ht,ts,d,lower,edge⟩ := pair_bounds hi sm hs a (fun i j => r (e (c i j))) lt
    (fun k i j => cross k (e (c i j)))
  obtain ⟨u,hu,ut,cmp⟩ := decide_tests (pairs_small hi (hk.trans small.le)) ht
    (fun ij n => d ij.1 n ≤ r ij.2 n)
  have us := ut.trans ts
  by_contra none
  have overshoot (i : I) : ∃ k, ∀ᶠ n in along u, r (e k) n < d i n := by
    by_contra miss
    apply none
    refine ⟨u,hu,us,d i,fun j => (lower j i).filter_mono (restrict ut),fun j => ?_⟩
    rcases cmp (i,j) with h|h
    · exact h
    obtain ⟨k,hk'⟩ := co j
    exact (miss ⟨k,((hk'.filter_mono (restrict us)).and h).mono fun _ z =>
      z.1.trans_lt (lt_of_not_ge z.2)⟩).elim
  choose f bad using overshoot
  obtain ⟨i,j,ij,eq,ge⟩ := colors f
  have le := (down _ _ ge).filter_mono (restrict us)
  have bj := bad j
  rw [← eq] at bj
  have alive := live hu
  obtain ⟨n,⟨bi,bj'⟩,l,h⟩ := ((bad i).and bj |>.and
    (le.and ((edge i j ij).filter_mono (restrict ut)))).exists
  have small' := h.trans l
  rcases le_total (d i n) (d j n) with a'|a'
  · rw [min_eq_left a'] at small'
    exact bi.not_ge small'
  rw [min_eq_right a'] at small'
  exact bj'.not_ge small'

/-- No regularity of λ is assumed. Only proper initial segments are
used for centered selection. -/
theorem interpolate {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
    (hi : μ < towerNumber) (size : μ ≤ pseudoIntersectionNumber)
    (hs : s.Infinite) (a r : μ.ord.ToType → Path N)
    (lt : ∀ i j, i < j → ∀ᶠ n in along s, a i n < a j n)
    (cross : ∀ i j, ∀ᶠ n in along s, a i n ≤ r j n) :
    Interpolates s a r := by
  have card := mk_ord_toType μ
  have large := inf.trans card.ge
  have : Nonempty μ.ord.ToType := mk_ne_zero_iff.mp (aleph0_pos.trans_le large).ne'
  have bound := card.trans_lt hi
  obtain ⟨t,ht,ts,cmp⟩ := decide_tests (pairs_small bound large) hs
    (fun ij n => r ij.1 n ≤ r ij.2 n)
  let R := fun i j => ∀ᶠ n in along t, r i n ≤ r j n
  have total (i j) : R i j ∨ R j i := (cmp (i,j)).imp_right fun h =>
    h.mono fun _ b => le_of_not_ge b
  obtain ⟨κ,hκ,e,co,down⟩ := right_sequence R
    (fun h k => (h.and k).mono fun _ z => z.1.trans z.2) total
  have lt' := fun i j h => (lt i j h).filter_mono (restrict ts)
  have cross' := fun i j => (cross i j).filter_mono (restrict ts)
  suffices Interpolates t a r by
    obtain ⟨p,hp,pt,rest⟩ := this
    exact ⟨p,hp,pt.trans ts,rest⟩
  rcases (hκ.trans card.le).eq_or_lt with eq|l
  · subst κ
    exact balanced bound ht a r lt' cross' e co down
  rcases lt_or_ge κ ℵ₀ with h|h
  · exact finite_end h ht a r cross' e co down
  have sm (i : μ.ord.ToType) : #(Iio i) < pseudoIntersectionNumber :=
    (mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_le (card.le.trans size)
  exact asymmetric bound sm ht a r lt' cross' h (l.trans_eq card.symm) e co down

end FiniteSelection
end InfinitaryCombinatorics.Invariants
