import InfinitaryCombinatorics.PCF.ClubGuess

/-! Small ladders and the continuous points of a long recursion. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {τ θ : Cardinal.{u}}

noncomputable def ladder (τ : Cardinal.{u}) (δ : Point θ) : Set (Point θ) :=
  if Order.cof (Iio δ) = τ then
    {x | x < δ ∧ ∀ w < x, ∃ y : (Order.exists_cof_eq (Iio δ)).choose, w ≤ y.val.val ∧ y.val.val < x}
  else ∅

theorem ladder_lt {δ x : Point θ} (h : x ∈ ladder τ δ) : x < δ := by
  unfold ladder at h
  split at h
  · exact h.1
  · exact False.elim h

theorem ladder_small (δ : Point θ) : #(ladder τ δ) ≤ τ := by
  classical
  by_cases he : Order.cof (Iio δ) = τ
  · let A := (Order.exists_cof_eq (Iio δ)).choose
    have ha : IsCofinal A := (Order.exists_cof_eq (Iio δ)).choose_spec.1
    have step (x : ladder τ δ) : ∃ y : A, x.val ≤ y.val.val ∧
        ∀ z : A, x.val ≤ z.val.val → y ≤ z := by
      obtain ⟨y,hy,hle⟩ := ha ⟨x.val,ladder_lt x.property⟩
      obtain ⟨m,hm,hmin⟩ := wellFounded_lt.has_min {z : A | x.val ≤ z.val.val}
        ⟨⟨y,hy⟩,hle⟩
      exact ⟨m,hm,fun z hz => le_of_not_gt (hmin z hz)⟩
    choose f hf hmin using step
    have mono : StrictMono f := by
      intro x y hxy
      have hy : y.val ∈ ladder τ δ := y.property
      unfold ladder at hy
      simp only [if_pos he, mem_setOf_eq] at hy
      obtain ⟨t,ht,hlt⟩ := hy.2 x.val hxy
      exact (hmin x t ht).trans_lt (show t < f y from hlt.trans_le (hf y))
    exact (mk_le_of_injective mono.injective).trans_eq
      ((Order.exists_cof_eq (Iio δ)).choose_spec.2.trans he)
  · simp [ladder, he]

variable [Nonempty (Point θ)]
noncomputable def prior {X : Type u} [LinearOrder X] {i : X}
    (v : ∀ j, j < i → Point θ) : Point θ :=
  letI := WellFoundedLT.toOrderBot (Point θ)
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point θ)
  sSup (range fun j : Iio i => v j.val j.property)

noncomputable def priorAt {X : Type u} [LinearOrder X] (z : X → Point θ) (i : X) :
    Point θ := prior (i := i) fun j _ => z j

theorem prior_le {z : Point τ → Point θ} (hz : StrictMono z) {j i} (h : j < i) :
    z j ≤ priorAt z i := by
  letI := WellFoundedLT.toOrderBot (Point θ)
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point θ)
  exact le_csSup (show BddAbove (range fun j : Iio i => z j.val) from
    ⟨z i, forall_mem_range.mpr fun k => (hz k.property).le⟩) (mem_range_self (f := fun k : Iio i => z k.val) ⟨j,h⟩)

theorem ladder_club (hτ : τ.IsRegular) (hu : ℵ₀ < τ)
    (hθ : θ.IsRegular) (hs : τ < θ) (z : Point τ → Point θ) (hz : StrictMono z)
    (hprior : ∀ i, priorAt z i < z i) :
    ∃ δ, ∃ C : Set (Point τ), IsClub C ∧ ∀ i ∈ C, priorAt z i ∈ ladder τ δ := by
  classical
  letI := point_nonempty hτ
  letI := Cardinal.noMaxOrder hτ.aleph0_le
  letI := WellFoundedLT.toOrderBot (Point θ)
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point θ)
  obtain ⟨b,hb⟩ := strict_bound hθ ((mk_ord_toType _).trans_lt hs) z
  have hbd : BddAbove (range z) := ⟨b, forall_mem_range.mpr fun i => (hb i).le⟩
  let δ := sSup (range z)
  obtain ⟨hlt, he⟩ := sup_cofinality hτ hz hbd
  let A := (Order.exists_cof_eq (Iio δ)).choose
  have ha : IsCofinal A := (Order.exists_cof_eq (Iio δ)).choose_spec.1
  have step (j) : ∃ k, ∃ t : A, z j ≤ t.val.val ∧ t.val.val < z k := by
    obtain ⟨t,ht,hle⟩ := ha ⟨z j,hlt j⟩
    obtain ⟨_,⟨k,rfl⟩,h⟩ := (lt_csSup_iff hbd (range_nonempty z)).mp t.property
    exact ⟨k,⟨t,ht⟩,hle,h⟩
  choose k t hlo hhi using step
  have hn : Order.cof (Point τ) ≠ ℵ₀ := (hu.trans_eq ((cof_toType _).trans hτ.cof_ord).symm).ne'
  choose p hp using fun j => exists_gt (k j)
  have hd := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hτ) (fun j => Ici (p j)) (fun _ => PcfProject.isClub_Ici _)
  have hl := strictLimitPoints_isClub hn
    (show IsCofinal (univ : Set (Point τ)) from fun x => ⟨x,mem_univ _,le_rfl⟩)
  refine ⟨δ,_,hd.inter hn hl,fun i hi => ?_⟩
  have he' : Order.cof (Iio δ) = τ := he
  unfold ladder
  simp only [if_pos he', mem_setOf_eq]
  refine ⟨(hprior i).trans (hlt i),fun w hw => ?_⟩
  obtain ⟨j,hj⟩ := hi.2.1
  let r (x : Iio i) := z x.val
  have sub : range r ⊆ range z := by rintro _ ⟨x,rfl⟩; exact mem_range_self x.val
  obtain ⟨_,⟨x,rfl⟩,h⟩ := (lt_csSup_iff (hbd.mono sub) ⟨_,mem_range_self (f := r) ⟨j,hj⟩⟩).mp hw
  exact ⟨t x.val, h.le.trans (hlo x.val),
    (hhi x.val).trans_le (prior_le hz ((hp x.val).trans_le (hi.1 x.val x.property)))⟩

end InfinitaryCombinatorics.PCF
