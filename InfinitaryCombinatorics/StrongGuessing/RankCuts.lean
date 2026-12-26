import InfinitaryCombinatorics.StrongGuessing.RowMeets

/-! # Trimming by a fixed set of ranks

Mark any fixed set of ranks, then close the marks or take the
tail. A bounded set of marks is unchanged along all accumulation
points of the resulting tail.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


def rankMarks (C : X → Set X) (R : Set Ordinal.{u}) (z : X) :=
  {x ∈ C z | position (C z) x ∈ R}

theorem rankMarks_coherent (c : CoherentClubs C) (R : Set Ordinal.{u}) :
    Marks C (rankMarks C R) := by
  refine ⟨fun _ _ => Set.sep_subset _ _,?_⟩
  intro z l y yz a
  rw [rankMarks,rankMarks,c.2 z l y yz a]
  ext x
  constructor
  · rintro ⟨⟨m,k⟩,h⟩
    rw [position_cut _ (show x < y from k).le] at h
    exact ⟨⟨m,h⟩,k⟩
  rintro ⟨⟨m,h⟩,k⟩
  exact ⟨⟨m,k⟩,by rw [position_cut _ (show x < y from k).le]; exact h⟩

theorem rankMarks_size (C : X → Set X) (z : X) (B : Set (Index κ)) :
    #(rankMarks C (typein LT.lt '' B) z) ≤ #B := by
  let A := rankMarks C (typein LT.lt '' B) z
  have ex (x : A) : ∃ i : B, typein LT.lt i.val = position (C z) x.val := by
    obtain ⟨i,m,e⟩ := x.property.2
    exact ⟨⟨i,m⟩,e⟩
  choose f hf using ex
  apply mk_le_of_injective (f := f)
  intro x y h
  exact Subtype.ext (position_inj x.property.1 y.property.1
    ((hf x).symm.trans ((congrArg (fun t : B => typein LT.lt t.val) h).trans (hf y))))

theorem single_bounded (C : X → Set X) (θ : Ordinal.{u}) (z : X) :
    z ∉ StrictLimitPoints (rankMarks C {θ} z) := by
  intro a
  obtain ⟨v,l⟩ := a.1
  obtain ⟨x,m,_,xz⟩ := a.2 _ l
  obtain ⟨y,n,xy,_⟩ := a.2 _ xz
  exact xy.ne (position_inj m.1 n.1 ((show position (C z) x = θ from m.2).trans
    (show position (C z) y = θ from n.2).symm))

theorem single_stable (c : CoherentClubs C) (θ : Ordinal.{u}) :
    Stable (trim C (rankMarks C {θ})) (rankMarks C {θ}) := by
  intro z l y yz a
  exact ((rankMarks_coherent c {θ}).invariant c l yz a).2 (single_bounded C θ z)

theorem single_eq {θ : Ordinal.{u}} (m : x ∈ C z) (e : position (C z) x = θ) :
    rankMarks C {θ} z = {x} := by
  ext y
  exact ⟨fun n => position_inj n.1 m
    ((show position (C z) y = θ from n.2).trans e.symm),
    fun b => (show y = x from b).symm ▸ (show x ∈ rankMarks C {θ} z from ⟨m,e⟩)⟩


end InfinitaryCombinatorics.StrongGuessing
