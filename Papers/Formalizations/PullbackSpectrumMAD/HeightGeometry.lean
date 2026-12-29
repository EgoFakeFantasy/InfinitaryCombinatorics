import Formalizations.PullbackSpectrumMAD.RowCompletion

namespace PullbackSpectrumMAD
open Set

abbrev FullHeight := Row × ℤ
abbrev Height := Row × ℕ

def heightAction : ShiftAction (ℤ × ℤ) FullHeight where
  act d := {
    toFun x := ((x.1.1+d.1,x.1.2),x.2+d.2)
    invFun x := ((x.1.1-d.1,x.1.2),x.2-d.2)
    left_inv x := by rcases x with ⟨⟨r,s⟩,h⟩; simp
    right_inv x := by rcases x with ⟨⟨r,s⟩,h⟩; simp }
  zero := by ext x <;> simp
  add d e := by ext x <;> simp <;> omega

def SingleRow {X : Type} (c : X → ℤ) (s : Set X) : Prop := ∃ j, ∀ x ∈ s, c x = j

def LowerHeight (s : Set FullHeight) : Prop := ∃ z : ℤ, ∀ x ∈ s, z ≤ x.2

def FullTrans (s : Set FullHeight) : Prop :=
  RowFinite Prod.snd s ∧ LowerHeight s ∧
    (SingleRow (fun x => x.1.1) s ∨ RowFinite (fun x => x.1.1) s)

theorem finite_affine {X : Type} {c : X → ℤ} {s : Set X}
    (hs : RowFinite c s) (f : X → X) (k : ℤ) (hf : ∀ x, c (f x) = c x+k) :
    RowFinite c (f '' s) := by
  intro j
  refine ((hs (j-k)).image f).subset ?_
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  change c (f x) = j at hy
  rw [hf] at hy
  change c x = j-k
  omega

theorem single_affine {X : Type} {c : X → ℤ} {s : Set X}
    (hs : SingleRow c s) (f : X → X) (k : ℤ) (hf : ∀ x, c (f x) = c x+k) :
    SingleRow c (f '' s) := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨j+k,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [hf,hj x hx]

theorem fullTrans_mono {s t : Set FullHeight} (h : FullTrans s) (ht : t ⊆ s) : FullTrans t := by
  refine ⟨fun j => (h.1 j).subset (inter_subset_inter_left _ ht),?_,?_⟩
  · obtain ⟨z,hz⟩ := h.2.1
    exact ⟨z,fun _ h => hz _ (ht h)⟩
  · rcases h.2.2 with h|h
    · obtain ⟨z,hz⟩ := h
      exact Or.inl ⟨z,fun _ h => hz _ (ht h)⟩
    · exact Or.inr (fun j => (h j).subset (inter_subset_inter_left _ ht))

theorem fullTrans_shift {s : Set FullHeight} (h : FullTrans s) (d : ℤ × ℤ) :
    FullTrans (heightAction.act d '' s) := by
  refine ⟨finite_affine h.1 _ d.2 (fun _ => rfl),?_,?_⟩
  · obtain ⟨z,hz⟩ := h.2.1
    refine ⟨z+d.2,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change z+d.2 ≤ x.2+d.2
    have h := hz x hx
    omega
  · exact h.2.2.imp (fun h => single_affine h _ d.1 (fun _ => rfl))
      (fun h => finite_affine h _ d.1 (fun _ => rfl))

theorem different_singleRow_disjoint {s : Set FullHeight} (h : SingleRow (fun x => x.1.1) s)
    (d e : ℤ × ℤ) (hn : d.1 ≠ e.1) :
    (heightAction.act d '' s ∩ heightAction.act e '' s).Finite := by
  obtain ⟨j,hj⟩ := h
  refine finite_empty.subset ?_
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  have hp := congrArg (fun p : FullHeight => p.1.1) he
  change y.1.1+e.1 = x.1.1+d.1 at hp
  have hx' : x.1.1 = j := hj x hx
  have hy' : y.1.1 = j := hj y hy
  rw [hx',hy'] at hp
  exact (hn (by omega)).elim

theorem fullTrans_thin {s : Set FullHeight} (h : FullTrans s) (hs : s.Infinite) :
    ∃ t ⊆ s, t.Infinite ∧ AD (heightAction.Orbit t) ∧
      heightAction.Orbit t ⊆ {a | FullTrans a} := by
  have aux {e : ℕ → FullHeight} (he : ∀ n, e n ∈ s)
      (hg : GapSeq (fun x => x.2.natAbs) e)
      (hr : SingleRow (fun x => x.1.1) (range e) ∨
        GapSeq (fun x => x.1.1.natAbs) e) :
      ∃ t ⊆ s, t.Infinite ∧ AD (heightAction.Orbit t) ∧
        heightAction.Orbit t ⊆ {a | FullTrans a} := by
    let t := range e
    refine ⟨t,range_subset_iff.mpr he,infinite_range_of_injective (gap_injective hg),?_,?_⟩
    · refine ⟨?_,?_⟩
      · rintro _ ⟨k,rfl⟩
        exact (infinite_range_of_injective (gap_injective hg)).image (heightAction.act k).injective.injOn
      · rintro _ ⟨d,rfl⟩ _ ⟨f,rfl⟩ hn
        have hdf : d ≠ f := fun e => hn (congrArg (fun k => heightAction.act k '' t) e)
        by_cases he' : d.2 = f.2
        · have hd' : d.1 ≠ f.1 := fun h => hdf (Prod.ext h he')
          rcases hr with hs|hs
          · exact different_singleRow_disjoint hs d f hd'
          · exact sparse_intersection hs _ _ d.1 f.1 hd' (fun _ => rfl) (fun _ => rfl)
        · exact sparse_intersection hg _ _ d.2 f.2 he' (fun _ => rfl) (fun _ => rfl)
    · rintro _ ⟨d,rfl⟩
      exact fullTrans_shift (fullTrans_mono h (range_subset_iff.mpr he)) d
  rcases h.2.2 with hrow|hrow
  · obtain ⟨e,he,hg,_⟩ := twoGapSeq hs (fun x => x.2.natAbs) (fun x => x.2.natAbs)
      (rowFinite_bounded h.1) (rowFinite_bounded h.1)
    obtain ⟨j,hj⟩ := hrow
    exact aux he hg (Or.inl ⟨j,by rintro _ ⟨n,rfl⟩; exact hj _ (he n)⟩)
  · obtain ⟨e,he,hg,hr⟩ := twoGapSeq hs (fun x => x.2.natAbs) (fun x => x.1.1.natAbs)
      (rowFinite_bounded h.1) (rowFinite_bounded hrow)
    exact aux he hg (Or.inr hr)

theorem fullTrans_family : ∃ V : Set (Set FullHeight), AD V ∧
    heightAction.Invariant V ∧ (∀ a ∈ V, FullTrans a) ∧
    ∀ s, FullTrans s → s.Infinite → ∃ a ∈ V, (s ∩ a).Infinite := by
  have he : AD (∅ : Set (Set FullHeight)) := by simp [AD]
  have hi : heightAction.Invariant (∅ : Set (Set FullHeight)) := by
    simp [ShiftAction.Invariant]
  obtain ⟨V,_,hV,hVad,hVi,hM⟩ := heightAction.invariantCompletion he hi
    (P := {s | FullTrans s}) (fun s hs hi => fullTrans_thin hs hi)
  exact ⟨V,hVad,hVi, fun a ha => (hV ha).resolve_left (by simp), hM⟩

def natHeight (x : Height) : FullHeight := (x.1,(x.2 : ℤ))

theorem natHeight_inj : Function.Injective natHeight := by
  intro x y he
  apply Prod.ext
  · have h := congrArg Prod.fst he
    change x.1 = y.1 at h
    exact h
  · have h := congrArg Prod.snd he
    change (x.2 : ℤ) = (y.2 : ℤ) at h
    omega

def halfTrace (s : Set FullHeight) : Set Height := natHeight ⁻¹' s

theorem negative_finite {s : Set FullHeight} (h : FullTrans s) :
    (s ∩ {x | x.2 < 0}).Finite := by
  obtain ⟨l,hl⟩ := h.2.1
  refine ((finite_Icc l (0 : ℤ)).biUnion (fun j _ => h.1 j)).subset ?_
  rintro x ⟨hx,hx'⟩
  exact mem_iUnion₂.mpr ⟨x.2,⟨hl x hx,le_of_lt hx'⟩,hx,rfl⟩

theorem halfTrace_infinite {s : Set FullHeight} (h : FullTrans s) (hi : s.Infinite) :
    (halfTrace s).Infinite := by
  have hh := hi.sdiff (negative_finite h)
  intro hf
  apply hh
  refine (hf.image natHeight).subset ?_
  rintro x ⟨hx,hn⟩
  have hp : 0 ≤ x.2 := by
    by_contra! hh
    exact hn ⟨hx,hh⟩
  refine ⟨(x.1,x.2.toNat),?_,?_⟩
  · change (x.1,(x.2.toNat : ℤ)) ∈ s
    simpa [Int.toNat_of_nonneg hp] using hx
  · simp [natHeight,Int.toNat_of_nonneg hp]

theorem halfTrace_ad {V : Set (Set FullHeight)} (hV : AD V)
    (hF : ∀ s ∈ V, FullTrans s) : AD (halfTrace '' V) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact halfTrace_infinite (hF _ ha) (hV.1 _ ha)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hn
    exact (hV.2 a ha b hb (fun e => hn (congrArg halfTrace e))).preimage natHeight_inj.injOn

theorem halfTrace_injective {V : Set (Set FullHeight)} (hV : AD V)
    (hF : ∀ s ∈ V, FullTrans s) : InjOn halfTrace V := by
  intro a ha b hb he
  by_contra hn
  have hf : (halfTrace a ∩ halfTrace b).Finite :=
    (hV.2 a ha b hb hn).preimage natHeight_inj.injOn
  exact (halfTrace_infinite (hF _ ha) (hV.1 _ ha))
    (by simpa [he] using hf)

end PullbackSpectrumMAD
