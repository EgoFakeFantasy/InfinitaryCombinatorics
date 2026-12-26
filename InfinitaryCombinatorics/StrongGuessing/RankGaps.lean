import InfinitaryCombinatorics.StrongGuessing.RankCuts

/-! # A coherent upper bound for the marked ranks

At a singular predecessor mark a sparse cofinal set of ranks.
When the marks are bounded, their set of ranks is invariant on
accumulation points of the trimmed club. Use a missing rank to
label such rows. Different requests can share a label, but choosing
one request per label still gives cofinally many lengths.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable (P : Set (Index κ))

def sparse (C : X → Set X) := rankMarks C (typein LT.lt '' P)

def visible (C : X → Set X) (z : X) := {i : P | typein LT.lt i.val < typeLT (C z)}

theorem sparse_bounded (c : CoherentClubs C) (l : Limit z)
    (small : #P < Order.cof (Iio z)) : z ∉ StrictLimitPoints (sparse P C z) := by
  intro a
  have sub := ((rankMarks_coherent c (typein LT.lt '' P)).sub _ l).trans (c.1 z l).1
  exact small.not_ge ((ShelahGuessing.cof_of_trace sub a).le.trans
    ((Order.cof_le_cardinalMk _).trans (rankMarks_size C z P)))

theorem visible_trace (c : CoherentClubs C) (l : Limit z) (yz : y < z)
    (a : y ∈ StrictLimitPoints (trim C (sparse P C) z))
    (b : z ∉ StrictLimitPoints (sparse P C z)) : visible P C y = visible P C z := by
  have m : Marks C (sparse P C) := rankMarks_coherent c _
  have old := strictLimitPoints_mono (m.subset c l) a
  have eq := (m.invariant c l yz a).2 b
  ext i
  constructor
  · exact fun h => (show typein LT.lt i.val < typeLT (C y) from h).trans (c.drop l yz old)
  intro h
  obtain ⟨x,n,k⟩ := position_surj (show typein LT.lt i.val < typeLT (C z) from h)
  have t : x ∈ sparse P C z := ⟨n,i.val,i.property,k.symm⟩
  have ny := m.sub y (strictLimitPoints_mono (subset_univ _) old) (eq.symm ▸ t)
  have xy := (c.1 y (strictLimitPoints_mono (subset_univ _) old)).1 ny
  have e : position (C y) x = typein LT.lt i.val := by
    rw [c.2 z l y yz old,position_cut _ (show x < y from xy).le,k]
  exact e.symm.trans_lt (position_lt ny)

variable [Nonempty P]

open scoped Classical in
def missing (s : Set P) := if h : ∃ i, i ∉ s then h.choose else Classical.arbitrary P

open scoped Classical in
def stamp (C : X → Set X) (z : X) :=
  if z ∈ StrictLimitPoints (sparse P C z) then Classical.arbitrary P
  else missing P (visible P C z)

theorem stamp_stable (c : CoherentClubs C) :
    Stable (trim C (sparse P C)) (stamp P C) := by
  intro z l y yz a
  have m : Marks C (sparse P C) := rankMarks_coherent c _
  have iff := (m.invariant c l yz a).1
  by_cases b : z ∈ StrictLimitPoints (sparse P C z)
  · rw [stamp,ite_eq_left (iff.mpr b),stamp,ite_eq_left b]
  rw [stamp,ite_eq_right (mt iff.mp b),stamp,ite_eq_right b,visible_trace P c l yz a b]

theorem missing_above (co : IsCofinal P) (small : #(C z) < κ) :
    typeLT (C z) ≤ typein LT.lt (missing P (visible P C z)).val := by
  obtain ⟨i,h⟩ := index_of_lt (show typeLT (C z) < κ.ord from lt_ord.mpr small)
  obtain ⟨j,m,k⟩ := co i
  have ex : ∃ j, j ∉ visible P C z :=
    ⟨⟨j,m⟩,not_lt_of_ge (h.ge.trans ((typein_le_typein LT.lt).mpr k.not_gt))⟩
  rw [missing,dite_eq_left ex]
  exact le_of_not_gt ex.choose_spec

theorem cofinal_choices (co : IsCofinal P) (len : typeLT P = (Order.cof (Index κ)).ord)
    (f : P → P) (h : ∀ i, i < f i) :
    ∀ θ < κ.ord, ∃ j : P, θ ≤ typein LT.lt (Function.invFun f (f j)).val := by
  intro θ lt
  obtain ⟨v,hv⟩ := index_of_lt lt
  obtain ⟨w,m,l⟩ := co v
  let k : P := ⟨w,m⟩
  by_contra! no
  have prev (j : P) : Function.invFun f (f j) < k :=
    show (Function.invFun f (f j)).val < w from
      (typein_lt_typein LT.lt).mp ((no j).trans_le (hv.ge.trans ((typein_le_typein LT.lt).mpr l.not_gt)))
  let g (j : Iio k) := (f j.val).val
  have hc : IsCofinal (range g) := by
    intro x
    obtain ⟨y,n,le⟩ := co x
    let j : P := ⟨y,n⟩
    refine ⟨_,mem_range_self (f := g) (⟨_,prev j⟩ : Iio k),?_⟩
    change x ≤ (f (Function.invFun f (f j))).val
    rw [Function.invFun_eq (f := f) ⟨j,rfl⟩]
    exact le.trans (show j < f j from h j).le
  have small : #(Iio k) < Order.cof (Index κ) :=
    lt_ord.mp ((typein_lt_type LT.lt k).trans_eq len)
  exact small.not_ge ((Order.cof_le hc).trans mk_range_le)


end InfinitaryCombinatorics.StrongGuessing
