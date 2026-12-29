import Formalizations.PullbackSpectrumMAD.Transversals

namespace PullbackSpectrumMAD
open Set

def horizontalAction (X : Type) : ShiftAction ℤ (ℤ × X) where
  act k := {
    toFun p := (p.1+k,p.2)
    invFun p := (p.1-k,p.2)
    left_inv p := by cases p; simp
    right_inv p := by cases p; simp }
  zero := by ext p <;> simp
  add g h := by ext p <;> simp <;> omega

theorem horizontal_invariant_finite {X : Type} {s : Set (ℤ × X)}
    (h : RowFinite Prod.fst s) (k : ℤ) :
    RowFinite Prod.fst ((horizontalAction X).act k '' s) := by
  intro j
  refine ((h (j-k)).image ((horizontalAction X).act k)).subset ?_
  rintro p ⟨⟨x,hx,rfl⟩,hj⟩
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  change x.1 + k = j at hj
  change x.1 = j-k
  omega

theorem horizontal_thinning {X : Type} (s : Set (ℤ × X))
    (hs : RowFinite Prod.fst s) (hi : s.Infinite) :
    ∃ t ⊆ s, t.Infinite ∧ AD ((horizontalAction X).Orbit t) ∧
      (horizontalAction X).Orbit t ⊆ {s | RowFinite Prod.fst s} := by
  obtain ⟨e,he,hgap,_⟩ := twoGapSeq hi (fun x => x.1.natAbs) (fun x => x.1.natAbs)
    (rowFinite_bounded hs) (rowFinite_bounded hs)
  let t := range e
  refine ⟨t,range_subset_iff.mpr he,infinite_range_of_injective (gap_injective hgap),?_,?_⟩
  · refine ⟨?_,?_⟩
    · rintro _ ⟨k,rfl⟩
      exact (infinite_range_of_injective (gap_injective hgap)).image ((horizontalAction X).act k).injective.injOn
    · rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ hn
      have hkl : k ≠ l := fun h => hn (congrArg (fun g => (horizontalAction X).act g '' t) h)
      exact sparse_intersection hgap _ _ k l hkl (fun _ => rfl) (fun _ => rfl)
  · rintro _ ⟨k,rfl⟩
    exact horizontal_invariant_finite (fun j => (hs j).subset (inter_subset_inter_left _ (range_subset_iff.mpr he))) k

def rowLift (j : ℤ) (s : Set Node) : Set Row := (fun p => (j,p)) '' s

@[simp] theorem mem_rowLift {j : ℤ} {s : Set Node} {x : Row} : x ∈ rowLift j s ↔ x.1 = j ∧ x.2 ∈ s := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨rfl,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨x.2,hp,Prod.ext h.symm rfl⟩

@[simp] theorem rowSection_lift (j : ℤ) (s : Set Node) : rowSection j (rowLift j s) = s := by
  ext p; simp [rowSection]

theorem rowLift_infinite {j : ℤ} {s : Set Node} (h : s.Infinite) : (rowLift j s).Infinite :=
  h.image (Function.Injective.injOn (fun x y e => congrArg Prod.snd e))

theorem rowLift_shift (j k : ℤ) (s : Set Node) :
    (horizontalAction Node).act k '' rowLift j s = rowLift (j+k) s := by
  rw [rowLift,rowLift,image_image]
  rfl

theorem horizontal_rowActor (I L : Type) (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) (i : I) (k j : ℤ) :
    (horizontalAction Node).act j '' rowActor label seed t i k =
      rowActor label seed t i (k+j) :=
  rowActor_shift label seed t i k j

theorem rowSection_shift (a : Set Row) (j k : ℤ) :
    rowSection (j+k) ((horizontalAction Node).act k '' a) = rowSection j a := by
  ext s
  constructor
  · rintro ⟨x,hx,h⟩
    have hx' : x = (j,s) := by
      apply Prod.ext
      · have h' := congrArg Prod.fst h
        change x.1+k=j+k at h'
        omega
      · have h' := congrArg Prod.snd h
        change x.2 = s at h'
        exact h'
    simpa [rowSection,hx'] using hx
  · intro h
    exact ⟨(j,s),h,rfl⟩

theorem rowSection_ad {A : Set (Set Row)} (hA : AD A) (j : ℤ) :
    AD {s | s.Infinite ∧ ∃ a ∈ A, rowSection j a = s} := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro s ⟨_,a,ha,rfl⟩ t ⟨_,b,hb,rfl⟩ hn
  have hne : a ≠ b := fun e => hn (congrArg (rowSection j) e)
  exact ((hA.2 a ha b hb hne).preimage (fun _ _ _ _ e => congrArg Prod.snd e)).subset
    (fun _ hx => ⟨hx.1,hx.2⟩)

def RowSections (A : Set (Set Row)) (j : ℤ) : Set (Set Node) :=
  {s | s.Infinite ∧ ∃ a ∈ A, rowSection j a = s}

theorem rowSections_maximal {A : Set (Set Row)} (hA : MaxAD A) (j : ℤ) :
    MaxAD (RowSections A j) := by
  refine ⟨rowSection_ad hA.1 j,?_⟩
  intro s hs
  obtain ⟨a,ha,hi⟩ := hA.2 (rowLift j s) (rowLift_infinite hs)
  have hInf : (s ∩ rowSection j a).Infinite := by
    intro hf
    exact hi ((hf.image (fun x => (j,x))).subset (fun x hx => by
      have hh := mem_rowLift.mp hx.1
      exact ⟨x.2,⟨hh.2,by simpa [rowSection,← hh.1] using hx.2⟩,
        Prod.ext hh.1.symm rfl⟩))
  exact ⟨rowSection j a,⟨hInf.mono inter_subset_right,a,ha,rfl⟩,hInf⟩

end PullbackSpectrumMAD
