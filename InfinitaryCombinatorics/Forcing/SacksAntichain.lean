import InfinitaryCombinatorics.Forcing.SacksCodes

/-! Fixing the even digits gives continuum many incompatible
conditions. In particular the size bound for the forcing is sharp. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Sacks

private theorem even_digits (x : Space) :
    ∃ p : Poset, ∀ y ∈ p.val, ∀ n, y (2*n) = x n := by
  let C := {y : Space | ∀ n, y (2*n) = x n}
  have cl : IsClosed C := by
    simp only [C,setOf_forall]
    exact isClosed_iInter fun n => isClosed_eq (continuous_apply _) continuous_const
  let f (z : Space) : Space := fun k => if k % 2 = 0 then x (k/2) else z (k/2)
  have sub : range f ⊆ C := by
    rintro _ ⟨z,rfl⟩ n
    simp [f]
  have inj : Function.Injective f := by
    intro z w h
    funext n
    have e := congrFun h (2*n+1)
    simpa only [f,if_neg (show ¬ (2*n+1)%2 = 0 by omega),
      show (2*n+1)/2 = n by omega] using e
  obtain ⟨K,h,n,l⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable cl (large sub inj)
  exact ⟨⟨K,h,n⟩,fun _ hy => l hy⟩

theorem antichain :
    ∃ A : Set Poset, #A = 𝔠 ∧ A.Pairwise (fun p q => ¬ Compatible p q) := by
  choose p hp using even_digits
  have eq (x y : Space) (h : Compatible (p x) (p y)) : x = y := by
    obtain ⟨q,l,r⟩ := h
    obtain ⟨z,hz⟩ := q.property.2
    exact funext fun n => (hp x z (l hz) n).symm.trans (hp y z (r hz) n)
  have inj : Function.Injective p := fun x y e => eq x y ⟨_,le_rfl,e.le⟩
  refine ⟨range p,?_,?_⟩
  · simpa only [Space,mk_arrow,lift_id,mk_nat,mk_bool,two_power_aleph0] using
      mk_range_eq_of_injective inj
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne h
  exact ne (congrArg p (eq x y h))

theorem not_ccc : ¬ CCC Poset := by
  obtain ⟨A,e,anti⟩ := antichain
  exact fun cc => aleph0_lt_continuum.not_ge
    (e.ge.trans (le_aleph0_iff_set_countable.mpr (cc A anti)))

theorem size_eq : #Poset = 𝔠 := by
  obtain ⟨A,e,_⟩ := antichain
  exact size.antisymm (e.ge.trans (mk_set_le _))

end Sacks

end InfinitaryCombinatorics.Forcing
