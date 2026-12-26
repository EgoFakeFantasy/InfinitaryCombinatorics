import InfinitaryCombinatorics.StrongGuessing.Exclusions

/-! # Inserting long tails into square gaps

For every noninitial isolated endpoint d of a row, insert the
tail of C d above all earlier row members and above rank η.
At an old accumulation point the insertion commutes with the cut.
At a new accumulation point only one inserted interval can
contribute cofinally.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable {η : Ordinal.{u}} {d : X}

def interval (C : X → Set X) (η : Ordinal.{u}) (u : Set X) (d : X) : Set X :=
  {x | Limit d ∧ x ∈ C d ∧ x < d ∧ η < position (C d) x ∧
    u.Nonempty ∧ ∀ v ∈ u, v < x}

def pad (C : X → Set X) (η : Ordinal.{u}) (s : Set X) : Set X :=
  s ∪ {x | ∃ d ∈ s, x ∈ interval C η (s ∩ Iio d) d}

theorem pad_below (C : X → Set X) (η : Ordinal.{u}) (h : s ⊆ Iio z) :
    pad C η s ⊆ Iio z := by
  rintro x (m|⟨d,n,f⟩)
  · exact h m
  exact f.2.2.1.trans (h n)

theorem pad_cut (C : X → Set X) (η : Ordinal.{u}) (s : Set X) (y : X) :
    pad C η s ∩ Iio y = pad C η (s ∩ Iio y) ∪
      {x | x < y ∧ ∃ d ∈ s, y ≤ d ∧ x ∈ interval C η (s ∩ Iio d) d} := by
  ext x
  constructor
  · rintro ⟨m|⟨d,n,f⟩,l⟩
    · exact .inl (.inl ⟨m,l⟩)
    rcases lt_or_ge d y with h|h
    · exact .inl (.inr ⟨d,⟨n,h⟩,by rw [cut_cut s h.le]; exact f⟩)
    exact .inr ⟨l,d,n,h,f⟩
  rintro ((⟨m,l⟩|⟨d,⟨n,h⟩,f⟩)|⟨l,d,n,_,f⟩)
  · exact ⟨.inl m,l⟩
  · exact ⟨.inr ⟨d,n,by rw [cut_cut s (show d < y from h).le] at f; exact f⟩,
      f.2.2.1.trans h⟩
  exact ⟨.inr ⟨d,n,f⟩,l⟩

theorem pad_old (C : X → Set X) (η : Ordinal.{u}) (a : y ∈ StrictLimitPoints s) :
    pad C η s ∩ Iio y = pad C η (s ∩ Iio y) := by
  rw [pad_cut,union_eq_self_of_subset_right]
  rintro x ⟨l,d,_,h,f⟩
  obtain ⟨w,m,k,t⟩ := a.2 _ l
  exact (k.not_ge (f.2.2.2.2.2 w ⟨m,t.trans_le h⟩).le).elim

/-- Every inserted point below y coming from a row ending at or
above y belongs to the first such interval. -/
theorem first_interval (l : x < y) (h : y ≤ d)
    (f : x ∈ interval C η (s ∩ Iio d) d) :
    s ∩ Iio d = s ∩ Iio y := by
  refine Subset.antisymm (fun _ m => ⟨m.1,?_⟩) (inter_subset_inter_right _ (Iio_subset_Iio h))
  exact (f.2.2.2.2.2 _ m).trans l

omit [WellFoundedLT X] in
theorem first_unique {v : X} (m : d ∈ s) (n : v ∈ s)
    (eq : s ∩ Iio d = s ∩ Iio v) : d = v := by
  rcases lt_trichotomy d v with l|e|l
  · have t : d ∈ s ∩ Iio d := eq.symm ▸ (show d ∈ s ∩ Iio v from ⟨m,l⟩)
    exact (lt_irrefl _ t.2).elim
  · exact e
  have t : v ∈ s ∩ Iio v := eq ▸ (show v ∈ s ∩ Iio d from ⟨n,l⟩)
  exact (lt_irrefl _ t.2).elim

theorem pad_new (m : d ∈ s) (h : y ≤ d) (eq : s ∩ Iio d = s ∩ Iio y) :
    pad C η s ∩ Iio y =
      pad C η (s ∩ Iio y) ∪ (interval C η (s ∩ Iio y) d ∩ Iio y) := by
  rw [pad_cut]
  apply congrArg (fun u => pad C η (s ∩ Iio y) ∪ u)
  ext x
  constructor
  · rintro ⟨l,v,n,k,f⟩
    have e := first_unique m n (eq.trans (first_interval l k f).symm)
    subst v
    exact ⟨by rw [← eq]; exact f,l⟩
  rintro ⟨f,l⟩
  exact ⟨l,d,m,h,by rw [eq]; exact f⟩


end InfinitaryCombinatorics.StrongGuessing
