import Formalizations.PullbackSpectrumMAD.Horizontal

namespace PullbackSpectrumMAD
open Set

abbrev Outer := ℤ × ℕ

def outerLift (j : ℤ) (a : Set ℕ) : Set Outer := (fun n => (j,n)) '' a

def outerSection (j : ℤ) (a : Set Outer) : Set ℕ := {n | (j,n) ∈ a}

@[simp] theorem mem_outerLift {j : ℤ} {a : Set ℕ} {x : Outer} :
    x ∈ outerLift j a ↔ x.1=j ∧ x.2∈a := by
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨rfl,hn⟩
  · rintro ⟨h,hn⟩
    exact ⟨x.2,hn,Prod.ext h.symm rfl⟩

theorem outerLift_infinite {j : ℤ} {a : Set ℕ} (ha : a.Infinite) :
    (outerLift j a).Infinite := ha.image (Function.Injective.injOn (fun _ _ e => congrArg Prod.snd e))

theorem outerLift_inj (j : ℤ) : Function.Injective (outerLift j) := by
  intro a b h
  ext x
  have he := Set.ext_iff.mp h (j,x)
  simpa using he

def OuterLevels (K : ℤ → Set (Set ℕ)) : Set (Set Outer) :=
  {a | ∃ j, ∃ s ∈ K j, outerLift j s = a}

def trimOuter (a : Set Outer) : Set Outer := a \ Prod.fst ⁻¹' {0}

theorem trimOuter_finite {u : Set Outer} (h : RowFinite Prod.fst u) : (u \ trimOuter u).Finite :=
  (h 0).subset (by intro x hx; exact ⟨hx.1,by
    change x.1=0
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩⟩)

theorem trimOuter_infinite {u : Set Outer} (h : RowFinite Prod.fst u) (hi : u.Infinite) :
    (trimOuter u).Infinite := by
  refine (hi.sdiff (h 0)).mono ?_
  rintro x ⟨hx,hn⟩
  exact ⟨hx,fun h' => hn ⟨hx,h'⟩⟩

theorem trimOuter_rowfinite {u : Set Outer} (h : RowFinite Prod.fst u) :
    RowFinite Prod.fst (trimOuter u) := fun j => (h j).subset (inter_subset_inter_left _ sdiff_subset)

theorem trimOuter_injOn {U : Set (Set Outer)} (hU : AD U)
    (hFin : ∀ u ∈ U, RowFinite Prod.fst u) : InjOn trimOuter U := by
  intro a ha b hb he
  by_contra hn
  have hf : (trimOuter a ∩ trimOuter b).Finite := (hU.2 a ha b hb hn).subset (inter_subset_inter sdiff_subset sdiff_subset)
  exact (trimOuter_infinite (hFin a ha) (hU.1 a ha))
    (by simpa [← he] using hf)

theorem trimOuter_ad {U : Set (Set Outer)} (hU : AD U)
    (hFin : ∀ u ∈ U, RowFinite Prod.fst u) : AD (trimOuter '' U) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact trimOuter_infinite (hFin a ha) (hU.1 _ ha)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hn
    exact (hU.2 a ha b hb (fun e => hn (congrArg trimOuter e))).subset
      (inter_subset_inter sdiff_subset sdiff_subset)

theorem outerTrans_family : ∃ U : Set (Set Outer), AD U ∧
    (horizontalAction ℕ).Invariant U ∧ (∀ a ∈ U, RowFinite Prod.fst a) ∧
    ∀ s, RowFinite Prod.fst s → s.Infinite → ∃ a ∈ U, (s∩a).Infinite := by
  have he : AD (∅ : Set (Set Outer)) := by simp [AD]
  have hi : (horizontalAction ℕ).Invariant (∅ : Set (Set Outer)) := by simp [ShiftAction.Invariant]
  obtain ⟨U,_,hU,hAd,hInv,hMax⟩ := (horizontalAction ℕ).invariantCompletion he hi
    (P := {s | RowFinite Prod.fst s}) (fun s hs hi => horizontal_thinning s hs hi)
  exact ⟨U,hAd,hInv,fun a ha => (hU ha).resolve_left (by simp),hMax⟩

theorem outerLevels_ad {K : ℤ → Set (Set ℕ)} (hK : ∀ j, AD (K j)) : AD (OuterLevels K) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨j,s,hs,rfl⟩
    exact outerLift_infinite ((hK j).1 s hs)
  · rintro _ ⟨j,s,hs,rfl⟩ _ ⟨k,t,ht,rfl⟩ hn
    by_cases h : j=k
    · subst k
      have hf := (hK j).2 s hs t ht (fun e => hn (congrArg (outerLift j) e))
      refine (hf.image (fun n => (j,n))).subset ?_
      intro x hx
      have h1 := mem_outerLift.mp hx.1
      have h2 := mem_outerLift.mp hx.2
      exact ⟨x.2,⟨h1.2,h2.2⟩,Prod.ext h1.1.symm rfl⟩
    · refine finite_empty.subset ?_
      intro x hx
      exact (h ((mem_outerLift.mp hx.1).1.symm.trans (mem_outerLift.mp hx.2).1)).elim

def OuterActors (K : ℤ → Set (Set ℕ)) (U : Set (Set Outer)) : Set (Set Outer) :=
  OuterLevels K ∪ trimOuter '' U

theorem outerActors_maxAD {K : ℤ → Set (Set ℕ)} (hK : ∀ j, MaxAD (K j))
    {U : Set (Set Outer)} (hU : AD U) (hFin : ∀ u ∈ U, RowFinite Prod.fst u)
    (hHit : ∀ s, RowFinite Prod.fst s → s.Infinite → ∃ a ∈ U, (s∩a).Infinite) :
    MaxAD (OuterActors K U) := by
  refine ⟨ShiftAction.ad_union_of_orthogonal (outerLevels_ad fun j => (hK j).1)
    (trimOuter_ad hU hFin) ?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨j,s,hs,rfl⟩
    exact ((trimOuter_rowfinite (hFin a ha)) j).subset
      (fun x hx => ⟨hx.1,(mem_outerLift.mp hx.2).1⟩)
  · intro s hs
    by_cases h : RowFinite Prod.fst s
    · obtain ⟨a,ha,hi⟩ := hHit s h hs
      refine ⟨trimOuter a,Or.inr ⟨a,ha,rfl⟩,?_⟩
      apply (hi.sdiff (hFin a ha 0)).mono
      rintro x ⟨⟨hxs,hxa⟩,hn⟩
      exact ⟨hxs,hxa,fun h => hn ⟨hxa,h⟩⟩
    · unfold RowFinite at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      have hi : (outerSection j s).Infinite := by
        intro hf
        apply hj
        refine (hf.image (fun x => (j,x))).subset ?_
        intro x hx
        have hr : x.1 = j := hx.2
        exact ⟨x.2,by simpa [outerSection,← hr] using hx.1,Prod.ext hr.symm rfl⟩
      obtain ⟨b,hb,hi'⟩ := (hK j).2 _ hi
      refine ⟨outerLift j b,Or.inl ⟨j,b,hb,rfl⟩,?_⟩
      exact (hi'.image (Function.Injective.injOn (f := fun x : ℕ => (j,x))
        (fun _ _ e => congrArg Prod.snd e))).mono (by
          rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
          exact ⟨hx,mem_outerLift.mpr ⟨rfl,hb⟩⟩)

theorem maxAD_image {X Y : Type} (e : X ≃ Y) {A : Set (Set X)} (hA : MaxAD A) :
    MaxAD (Set.image e '' A) := by
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact (hA.1.1 a ha).image e.injective.injOn
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hn
      rw [← image_inter e.injective]
      exact (hA.1.2 a ha b hb (fun h => hn (congrArg (Set.image e) h))).image e
  · intro s hs
    obtain ⟨a,ha,hi⟩ := hA.2 (e.symm '' s) (hs.image e.symm.injective.injOn)
    refine ⟨e '' a,⟨a,ha,rfl⟩,?_⟩
    have h := hi.image e.injective.injOn
    rw [image_inter e.injective,image_image] at h
    simpa using h

end PullbackSpectrumMAD
