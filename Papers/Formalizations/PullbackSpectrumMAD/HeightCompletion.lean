import Formalizations.PullbackSpectrumMAD.HeightGeometry

namespace PullbackSpectrumMAD
open Set

def HeightFinite (s : Set Height) : Prop := ∀ h : ℕ, (s ∩ Prod.snd ⁻¹' {h}).Finite

def heightLift (h : ℕ) (s : Set Row) : Set Height := (fun x => (x,h)) '' s

@[simp] theorem mem_heightLift {h : ℕ} {s : Set Row} {x : Height} :
    x ∈ heightLift h s ↔ x.2 = h ∧ x.1 ∈ s := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨rfl,hp⟩
  · rintro ⟨hh,hp⟩
    exact ⟨x.1,hp,Prod.ext rfl hh.symm⟩

theorem heightLift_infinite {s : Set Row} {h : ℕ} (hs : s.Infinite) :
    (heightLift h s).Infinite := hs.image (Function.Injective.injOn (fun _ _ e => congrArg Prod.fst e))

def heightSection (h : ℕ) (s : Set Height) : Set Row := {x | (x,h) ∈ s}

def LevelFamily (K : ℕ → Set (Set Row)) : Set (Set Height) :=
  {a | ∃ h, ∃ s ∈ K h, heightLift h s = a}

theorem levelFamily_ad {K : ℕ → Set (Set Row)} (hK : ∀ h, AD (K h)) : AD (LevelFamily K) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨h,s,hs,rfl⟩
    exact heightLift_infinite ((hK h).1 _ hs)
  · rintro _ ⟨h,s,hs,rfl⟩ _ ⟨k,t,ht,rfl⟩ hn
    by_cases hh : h=k
    · subst k
      have hf := (hK h).2 s hs t ht (fun e => hn (congrArg (heightLift h) e))
      refine (hf.image (fun x => (x,h))).subset ?_
      intro x hx
      have h1 := mem_heightLift.mp hx.1
      have h2 := mem_heightLift.mp hx.2
      exact ⟨x.1,⟨h1.2,h2.2⟩,Prod.ext rfl h1.1.symm⟩
    · refine finite_empty.subset ?_
      intro x hx
      exact (hh ((mem_heightLift.mp hx.1).1.symm.trans (mem_heightLift.mp hx.2).1)).elim

theorem halfTrace_heightFinite {s : Set FullHeight} (h : FullTrans s) : HeightFinite (halfTrace s) := by
  intro n
  exact ((h.1 (n : ℤ)).preimage natHeight_inj.injOn).subset
    (fun x hx => by
      refine ⟨hx.1,?_⟩
      have he : x.2 = n := hx.2
      change (x.2 : ℤ) = (n : ℤ)
      omega)

theorem halfTrace_row {s : Set FullHeight} (h : FullTrans s) :
    SingleRow (fun x : Height => x.1.1) (halfTrace s) ∨ RowFinite (fun x : Height => x.1.1) (halfTrace s) := by
  rcases h.2.2 with h|h
  · obtain ⟨j,hj⟩ := h
    exact Or.inl ⟨j,fun x hx => hj (natHeight x) hx⟩
  · exact Or.inr (fun j => (h j).preimage natHeight_inj.injOn)

theorem halfTrace_hits {V : Set (Set FullHeight)} (_hV : ∀ a ∈ V, FullTrans a)
    (hHit : ∀ s, FullTrans s → s.Infinite → ∃ a ∈ V, (s ∩ a).Infinite)
    {s : Set Height} (hs : s.Infinite) (hf : HeightFinite s) :
    ∃ a ∈ V, (s ∩ halfTrace a).Infinite := by
  have liftTest (t : Set Height) (ht : t ⊆ s) (hti : t.Infinite)
      (hr : SingleRow (fun x : Height => x.1.1) t ∨ RowFinite (fun x : Height => x.1.1) t) :
      ∃ a ∈ V, (s ∩ halfTrace a).Infinite := by
    have hFull : FullTrans (natHeight '' t) := by
      refine ⟨?_,⟨0,?_⟩,?_⟩
      · intro j
        by_cases h : 0 ≤ j
        · refine (((hf j.toNat).subset (inter_subset_inter_left _ ht)).image natHeight).subset ?_
          rintro _ ⟨⟨x,hx,rfl⟩,hj⟩
          refine ⟨x,⟨hx,?_⟩,rfl⟩
          change x.2 = j.toNat
          change (x.2 : ℤ) = j at hj
          omega
        · refine finite_empty.subset ?_
          rintro _ ⟨⟨x,hx,rfl⟩,hj⟩
          change (x.2 : ℤ) = j at hj
          exact (h (by omega)).elim
      · rintro _ ⟨x,hx,rfl⟩
        change 0 ≤ (x.2 : ℤ)
        omega
      · rcases hr with hr|hr
        · obtain ⟨j,hj⟩ := hr
          exact Or.inl ⟨j,by rintro _ ⟨x,hx,rfl⟩; exact hj x hx⟩
        · right
          intro j
          refine ((hr j).image natHeight).subset ?_
          rintro _ ⟨⟨x,hx,rfl⟩,hj⟩
          exact ⟨x,⟨hx,hj⟩,rfl⟩
    obtain ⟨a,ha,hi⟩ := hHit _ hFull (hti.image natHeight_inj.injOn)
    refine ⟨a,ha,?_⟩
    intro hf
    exact hi ((hf.image natHeight).subset (by
      rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
      exact ⟨x,⟨ht hx,ha⟩,rfl⟩))
  by_cases h : RowFinite (fun x : Height => x.1.1) s
  · exact liftTest s Subset.rfl hs (Or.inr h)
  · unfold RowFinite at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact liftTest _ inter_subset_left hj
      (Or.inl ⟨j,fun x hx => hx.2⟩)

theorem heightFamily_maximal {K : ℕ → Set (Set Row)} (hK : ∀ h, MaxAD (K h))
    {V : Set (Set FullHeight)} (hVad : AD V) (hV : ∀ a ∈ V, FullTrans a)
    (hHit : ∀ s, FullTrans s → s.Infinite → ∃ a ∈ V, (s ∩ a).Infinite) :
    MaxAD (LevelFamily K ∪ halfTrace '' V) := by
  refine ⟨ShiftAction.ad_union_of_orthogonal (levelFamily_ad fun h => (hK h).1)
    (halfTrace_ad hVad hV) ?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨h,s,hs,rfl⟩
    exact (halfTrace_heightFinite (hV a ha) h).subset
      (fun x hx => ⟨hx.1,(mem_heightLift.mp hx.2).1⟩)
  · intro s hs
    by_cases h : HeightFinite s
    · obtain ⟨a,ha,hi⟩ := halfTrace_hits hV hHit hs h
      exact ⟨halfTrace a,Or.inr ⟨a,ha,rfl⟩,hi⟩
    · unfold HeightFinite at h
      push Not at h
      obtain ⟨n,hn⟩ := h
      have hi : (heightSection n s).Infinite := by
        intro hf
        apply hn
        refine (hf.image (fun x => (x,n))).subset ?_
        intro x hx
        have he : x.2 = n := hx.2
        exact ⟨x.1,by simpa [heightSection,← he] using hx.1,Prod.ext rfl he.symm⟩
      obtain ⟨a,ha,hi'⟩ := (hK n).2 _ hi
      refine ⟨heightLift n a,Or.inl ⟨n,a,ha,rfl⟩,?_⟩
      exact (hi'.image (Function.Injective.injOn (f := fun x : Row => (x,n))
        (fun _ _ e => congrArg Prod.fst e))).mono (by
          rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
          exact ⟨hx,mem_heightLift.mpr ⟨rfl,ha⟩⟩)

def horizontalHeight (j : ℤ) : Height ≃ Height where
  toFun x := (rowShift j x.1,x.2)
  invFun x := (rowShift (-j) x.1,x.2)
  left_inv x := by rcases x with ⟨⟨r,s⟩,h⟩; simp [rowShift]
  right_inv x := by rcases x with ⟨⟨r,s⟩,h⟩; simp [rowShift]

theorem horizontalHeight_level (j : ℤ) (h : ℕ) (s : Set Row) :
    horizontalHeight j '' heightLift h s = heightLift h ((horizontalAction Node).act j '' s) := by
  rw [heightLift,heightLift,image_image,image_image]
  rfl

theorem horizontalHeight_trace (j : ℤ) (a : Set FullHeight) :
    horizontalHeight j '' halfTrace a = halfTrace (heightAction.act (j,0) '' a) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨natHeight y,hy,by simp [heightAction,horizontalHeight,natHeight,rowShift]⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨(rowShift (-j) x.1,x.2),?_,?_⟩
    · change natHeight (rowShift (-j) x.1,x.2) ∈ a
      have hy' : natHeight (rowShift (-j) x.1,x.2) = y := by
        rcases y with ⟨⟨r,s⟩,h⟩
        rcases x with ⟨⟨r',s'⟩,h'⟩
        simp [heightAction,natHeight] at he
        simp [natHeight,rowShift,← he.1.1,← he.1.2,← he.2]
      rwa [hy']
    · rcases x with ⟨⟨r,s⟩,h⟩
      simp [horizontalHeight,rowShift]

theorem horizontalHeight_family {K : ℕ → Set (Set Row)}
    (hK : ∀ h, (horizontalAction Node).Invariant (K h))
    {V : Set (Set FullHeight)} (hV : heightAction.Invariant V)
    (j : ℤ) {a : Set Height} (ha : a ∈ LevelFamily K ∪ halfTrace '' V) :
    horizontalHeight j '' a ∈ LevelFamily K ∪ halfTrace '' V := by
  rcases ha with h|h
  · obtain ⟨n,s,hs,rfl⟩ := h
    exact Or.inl ⟨n,_,hK n s hs j,(horizontalHeight_level j n s).symm⟩
  · obtain ⟨s,hs,rfl⟩ := h
    exact Or.inr ⟨_,hV s hs (j,0),(horizontalHeight_trace j s).symm⟩

end PullbackSpectrumMAD
