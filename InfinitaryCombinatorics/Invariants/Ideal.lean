import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.Filters.Duality

/-! The four invariants of a proper ideal containing all singletons.
Their witness classes are exhibited before taking any minimum. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants
universe u
variable {X : Type u} (J : SetIdeal X)

def Admissible : Prop := J.IsProper ∧ ∀ x : X, J.Small (· ∈ ({x} : Set X))
def SmallFamily (A : Set (Set X)) : Prop := ∀ a ∈ A, J.Small (· ∈ a)
def AddWitness (A : Set (Set X)) : Prop := SmallFamily J A ∧ Positive J (⋃₀ A)
def Cover (A : Set (Set X)) : Prop := SmallFamily J A ∧ ⋃₀ A = Set.univ
def Basis (A : Set (Set X)) : Prop :=
  SmallFamily J A ∧ ∀ s : Set X, J.Small (· ∈ s) → ∃ a ∈ A, s ⊆ a

noncomputable def additivity := minimumSize (AddWitness J)
noncomputable def covering := minimumSize (Cover J)
noncomputable def uniformity := minimumSize (Positive J)
noncomputable def cofinality := minimumSize (Basis J)

variable {J}

theorem Basis.cover {A : Set (Set X)} (ha : Basis J A) (hj : Admissible J) : Cover J A := by
  refine ⟨ha.1, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨a, hm, hs⟩ := ha.2 _ (hj.2 x)
  exact ⟨a, hm, hs (mem_singleton x)⟩

theorem Cover.addWitness {A : Set (Set X)} (ha : Cover J A) (hj : J.IsProper) :
    AddWitness J A := ⟨ha.1, ha.2.symm ▸ (show Positive J Set.univ from hj)⟩

theorem minimum_basis (J : SetIdeal X) : ∃ A, Basis J A ∧ #A = cofinality J :=
  minimumSize_attained ⟨{s | J.Small (· ∈ s)}, fun _ h => h, fun s hs => ⟨s,hs,Subset.rfl⟩⟩

theorem minimum_cover (hj : Admissible J) : ∃ A, Cover J A ∧ #A = covering J := by
  obtain ⟨A,ha,_⟩ := minimum_basis J
  exact minimumSize_attained ⟨A,ha.cover hj⟩

theorem minimum_add (hj : Admissible J) : ∃ A, AddWitness J A ∧ #A = additivity J := by
  obtain ⟨A,ha,_⟩ := minimum_cover hj
  exact minimumSize_attained ⟨A,ha.addWitness hj.1⟩

theorem minimum_positive (hj : J.IsProper) : ∃ s, Positive J s ∧ #s = uniformity J :=
  minimumSize_attained ⟨Set.univ, hj⟩

theorem add_le_cov (hj : Admissible J) : additivity J ≤ covering J := by
  obtain ⟨A,ha,he⟩ := minimum_cover hj
  rw [← he]
  exact minimumSize_le (ha.addWitness hj.1)

theorem cov_le_cof (hj : Admissible J) : covering J ≤ cofinality J := by
  obtain ⟨A,ha,he⟩ := minimum_basis J
  rw [← he]
  exact minimumSize_le (ha.cover hj)

theorem add_le_non (hj : Admissible J) : additivity J ≤ uniformity J := by
  obtain ⟨s,hs,he⟩ := minimum_positive hj.1
  let f : X → Set X := fun x => {x}
  have hw : AddWitness J (f '' s) := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact hj.2 x
    · intro hn
      exact hs (J.subset_small hn (fun x hx => ⟨f x, mem_image_of_mem _ hx, mem_singleton x⟩))
  rw [← he]
  exact (minimumSize_le hw).trans mk_image_le

theorem non_le_cof (hj : J.IsProper) : uniformity J ≤ cofinality J := by
  obtain ⟨A,ha,he⟩ := minimum_basis J
  have hex (a : A) : ∃ x : X, x ∉ a.val := by
    by_contra! h
    exact hj (J.subset_small (ha.1 a a.property) (fun x _ => h x))
  choose f hf using hex
  have hp : Positive J (range f) := by
    intro hn
    obtain ⟨a,hm,hs⟩ := ha.2 _ hn
    exact hf ⟨a,hm⟩ (hs (mem_range_self _))
  rw [← he]
  exact (minimumSize_le hp).trans mk_range_le

theorem completeBelow_iff_add (hj : Admissible J) (κ : Cardinal.{u}) :
    CompleteBelow J κ ↔ κ ≤ additivity J := by
  constructor
  · intro h
    obtain ⟨A,ha,he⟩ := minimum_add hj
    rw [← he]
    refine le_of_not_gt fun hn => ha.2 ?_
    have hu := h hn (fun a : A => a.val) (fun a => ha.1 _ a.property)
    apply J.subset_small hu
    rintro x ⟨a,hm,hx⟩
    exact mem_iUnion.mpr ⟨⟨a,hm⟩,hx⟩
  · intro h ι hi f hf
    by_contra hn
    have hw : AddWitness J (range f) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨i,rfl⟩
        exact hf i
      · rw [sUnion_range]
        exact hn
    exact hi.not_ge (h.trans ((minimumSize_le hw).trans mk_range_le))

end InfinitaryCombinatorics.SetIdeal
