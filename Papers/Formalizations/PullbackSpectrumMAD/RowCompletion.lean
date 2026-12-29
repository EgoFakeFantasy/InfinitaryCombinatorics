import Formalizations.PullbackSpectrumMAD.RowGeometry

namespace PullbackSpectrumMAD
open Set

noncomputable def Distinguished {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) : Set (Set Row) :=
  range (fun z : I × ℤ => rowActor label seed t z.1 z.2)

theorem distinguished_ad {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) : AD (Distinguished label seed t) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨⟨i,k⟩,rfl⟩
    exact rowActor_infinite label seed t i k
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn
    exact rowActors_ad label seed t (fun e => hn (congrArg (fun z : I × ℤ => rowActor label seed t z.1 z.2) e))

theorem distinguished_inv {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) : (horizontalAction Node).Invariant (Distinguished label seed t) := by
  rintro _ ⟨⟨i,k⟩,rfl⟩ j
  exact ⟨(i,k+j),(horizontal_rowActor I L label seed t i k j).symm⟩

theorem rowSections_eq_zero {A : Set (Set Row)} (h : (horizontalAction Node).Invariant A)
    (j : ℤ) : RowSections A j = RowSections A 0 := by
  ext s
  constructor
  · rintro ⟨hi,a,ha,rfl⟩
    refine ⟨hi,_,h a ha (-j),?_⟩
    simpa using rowSection_shift a j (-j)
  · rintro ⟨hi,a,ha,rfl⟩
    refine ⟨hi,_,h a ha j,?_⟩
    simpa using rowSection_shift a 0 j

def LiftFamily (F : Set (Set Node)) : Set (Set Row) :=
  {a | ∃ j : ℤ, ∃ s ∈ F, rowLift j s = a}

theorem liftFamily_ad {F : Set (Set Node)} (h : AD F) : AD (LiftFamily F) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨j,s,hs,rfl⟩
    exact rowLift_infinite (h.1 s hs)
  · rintro _ ⟨j,s,hs,rfl⟩ _ ⟨k,t,ht,rfl⟩ hn
    by_cases h' : j=k
    · subst k
      have hf := h.2 s hs t ht (fun e => hn (congrArg (rowLift j) e))
      refine (hf.image (fun x => (j,x))).subset ?_
      intro x hx
      have h1 := mem_rowLift.mp hx.1
      have h2 := mem_rowLift.mp hx.2
      exact ⟨x.2,⟨h1.2,h2.2⟩,Prod.ext h1.1.symm rfl⟩
    · refine finite_empty.subset ?_
      intro x hx
      exact (h' ((mem_rowLift.mp hx.1).1.symm.trans (mem_rowLift.mp hx.2).1)).elim

theorem liftFamily_inv (F : Set (Set Node)) :
    (horizontalAction Node).Invariant (LiftFamily F) := by
  rintro _ ⟨j,s,hs,rfl⟩ k
  exact ⟨j+k,s,hs,(rowLift_shift j k s).symm⟩

theorem liftInter_finite {a : Set Row} {s : Set Node} {j : ℤ}
    (hf : (s ∩ rowSection j a).Finite) : (rowLift j s ∩ a).Finite := by
  refine (hf.image (fun x => (j,x))).subset ?_
  intro x hx
  have h := mem_rowLift.mp hx.1
  exact ⟨x.2,⟨h.2,by simpa [rowSection,← h.1] using hx.2⟩,Prod.ext h.1.symm rfl⟩

theorem liftInter_infinite {a : Set Row} {s : Set Node} {j : ℤ}
    (hi : (s ∩ rowSection j a).Infinite) : (rowLift j s ∩ a).Infinite := by
  refine (hi.image (Function.Injective.injOn (f := fun x : Node => (j,x)) (fun _ _ e => congrArg Prod.snd e))).mono ?_
  rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
  exact ⟨mem_rowLift.mpr ⟨rfl,hx⟩,ha⟩

def AllowedRow (B : Set (Set Node)) (a : Set Row) : Prop :=
  (∃ (j : ℤ) (s : Set Node), a = rowLift j s ∧ ∃ b ∈ B, s ⊆ b) ∨ RowFinite Prod.fst a

theorem completeRows {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) {B : Set (Set Node)} (hB : MaxAD B) :
    ∃ C : Set (Set Row), Distinguished label seed t ⊆ C ∧ MaxAD C ∧
      (horizontalAction Node).Invariant C ∧
      ∀ a ∈ C, a ∉ Distinguished label seed t → AllowedRow B a := by
  classical
  let D := Distinguished label seed t
  let F := RowSections D 0
  let P : Set (Set Node) := F ∪ {s | ∃ b ∈ B, s ⊆ b}
  have hD : AD D := distinguished_ad label seed t
  have hiD : (horizontalAction Node).Invariant D := distinguished_inv label seed t
  have hF : AD F := rowSection_ad hD 0
  obtain ⟨U,hFU,hUP,hU⟩ := restrictedCompletion hF (show F ⊆ P from subset_union_left)
    (fun s hi K _ _ _ _ => by
      obtain ⟨b,hb,hi'⟩ := hB.2 s hi
      exact ⟨s ∩ b,Or.inr ⟨b,hb,inter_subset_right⟩,hi',inter_subset_left⟩)
  let E := U \ F
  let K := D ∪ LiftFamily E
  have hE : AD E := hU.1.mono sdiff_subset
  have hK : AD K := ShiftAction.ad_union_of_orthogonal hD (liftFamily_ad hE) (by
    rintro _ ⟨j,s,hs,rfl⟩ a ha
    apply liftInter_finite
    have hin : (rowSection j a).Infinite := by
      obtain ⟨⟨i,k⟩,rfl⟩ := ha
      exact (rowActor_section label seed t i k j).1
    have haF : rowSection j a ∈ F := by
      change rowSection j a ∈ RowSections D 0
      rw [← rowSections_eq_zero hiD j]
      exact ⟨hin,a,ha,rfl⟩
    exact hU.1.2 s hs.1 _ (hFU haF) (fun e => hs.2 (e.symm ▸ haF)))
  have hiK : (horizontalAction Node).Invariant K := by
    intro a ha j
    rcases ha with h|h
    · exact Or.inl (hiD a h j)
    · exact Or.inr (liftFamily_inv E a h j)
  have rowHit (j : ℤ) (s : Set Node) (hs : s.Infinite) :
      ∃ a ∈ K, (s ∩ rowSection j a).Infinite := by
    obtain ⟨b,hb,hi⟩ := hU.2 s hs
    by_cases hbF : b ∈ F
    · change b ∈ RowSections D 0 at hbF
      rw [← rowSections_eq_zero hiD j] at hbF
      obtain ⟨_,a,ha,rfl⟩ := hbF
      exact ⟨a,Or.inl ha,hi⟩
    · refine ⟨rowLift j b,Or.inr ⟨j,b,⟨hb,hbF⟩,rfl⟩,?_⟩
      simpa using hi
  let RFin : Set (Set Row) := {s | RowFinite Prod.fst s}
  obtain ⟨C,hKC,hC,had,hiC,hMax⟩ :=
    (horizontalAction Node).invariantCompletion hK hiK
      (P := RFin) (fun s hs hi => horizontal_thinning s hs hi)
  refine ⟨C,subset_union_left.trans hKC,⟨had,?_⟩,hiC,?_⟩
  · intro s hs
    by_cases h : RowFinite Prod.fst s
    · exact hMax s h hs
    · unfold RowFinite at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      have hInf : (rowSection j s).Infinite := by
        intro hf
        apply hj
        refine (hf.image (fun p => (j,p))).subset ?_
        intro x hx
        have hr : x.1 = j := hx.2
        exact ⟨x.2,by simpa [rowSection,← hr] using hx.1,
          Prod.ext hr.symm rfl⟩
      obtain ⟨a,ha,hi⟩ := rowHit j _ hInf
      have hsub : (rowLift j (rowSection j s)) ⊆ s := by
        rintro _ ⟨x,hx,rfl⟩
        exact hx
      exact ⟨a,hKC ha,(liftInter_infinite hi).mono (inter_subset_inter_left _ hsub)⟩
  · intro a ha hnot
    rcases hC ha with h|h
    · rcases h with h|h
      · exact (hnot h).elim
      · obtain ⟨j,s,hs,rfl⟩ := h
        exact Or.inl ⟨j,s,rfl,(hUP hs.1).resolve_left hs.2⟩
    · exact Or.inr h

def TraceSeed (C : Set (Set Row)) : Set (Set Row) :=
  {a | ∃ j : ℤ, ∃ s ∈ RowSections C j, rowLift j s = a}

theorem traceSeed_inv {C : Set (Set Row)} (h : (horizontalAction Node).Invariant C) :
    (horizontalAction Node).Invariant (TraceSeed C) := by
  rintro _ ⟨j,s,hs,rfl⟩ k
  refine ⟨j+k,s,?_,(rowLift_shift j k s).symm⟩
  rw [rowSections_eq_zero h (j+k),← rowSections_eq_zero h j]
  exact hs

theorem traceSeed_ad {C : Set (Set Row)} (h : AD C) : AD (TraceSeed C) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨j,s,hs,rfl⟩
    exact rowLift_infinite hs.1
  · rintro _ ⟨j,s,hs,rfl⟩ _ ⟨k,t,ht,rfl⟩ hn
    by_cases h' : j=k
    · subst k
      have hf := (rowSection_ad h j).2 s hs t ht (fun e => hn (congrArg (rowLift j) e))
      refine (hf.image (fun x => (j,x))).subset ?_
      intro x hx
      have h1 := mem_rowLift.mp hx.1
      have h2 := mem_rowLift.mp hx.2
      exact ⟨x.2,⟨h1.2,h2.2⟩,Prod.ext h1.1.symm rfl⟩
    · refine finite_empty.subset ?_
      intro x hx
      exact (h' ((mem_rowLift.mp hx.1).1.symm.trans (mem_rowLift.mp hx.2).1)).elim

theorem completeTraces {C : Set (Set Row)} (hC : MaxAD C)
    (hiC : (horizontalAction Node).Invariant C) :
    ∃ C' : Set (Set Row), TraceSeed C ⊆ C' ∧ MaxAD C' ∧
      (horizontalAction Node).Invariant C' ∧
      ∀ a ∈ C', a ∈ TraceSeed C ∨ RowFinite Prod.fst a := by
  let RFin : Set (Set Row) := {s | RowFinite Prod.fst s}
  obtain ⟨C',hT,hC',had,hi,hits⟩ :=
    (horizontalAction Node).invariantCompletion (traceSeed_ad hC.1) (traceSeed_inv hiC)
      (P := RFin) (fun s hs hi => horizontal_thinning s hs hi)
  refine ⟨C',hT,⟨had,?_⟩,hi,fun a ha => hC' ha⟩
  intro s hs
  by_cases h : RowFinite Prod.fst s
  · exact hits s h hs
  · unfold RowFinite at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    have hInf : (rowSection j s).Infinite := by
      intro hf
      apply hj
      refine (hf.image (fun p => (j,p))).subset ?_
      intro x hx
      have hr : x.1 = j := hx.2
      exact ⟨x.2,by simpa [rowSection,← hr] using hx.1,
        Prod.ext hr.symm rfl⟩
    obtain ⟨b,hb,hi⟩ := (rowSections_maximal hC j).2 _ hInf
    have hin : (s ∩ rowLift j b).Infinite := by
      refine (hi.image (Function.Injective.injOn (f := fun x : Node => (j,x))
        (fun _ _ e => congrArg Prod.snd e))).mono ?_
      rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
      exact ⟨hx,mem_rowLift.mpr ⟨rfl,hb⟩⟩
    exact ⟨rowLift j b,hT ⟨j,b,hb,rfl⟩,hin⟩

end PullbackSpectrumMAD
