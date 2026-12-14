import InfinitaryCombinatorics.Forcing.MadMathias

/-! Exact ground tests for an arbitrary image of the Mathias real.
No bound on the fibres is needed for the finite-exception form. -/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set Cardinal

variable {A : Set (Set ℕ)} {u s : Set ℕ} {f : ℕ → ℕ}

/-- A direct image, not an inverse image or a name for a new map. -/
noncomputable def imageValue (A : Set (Set ℕ)) (u : Set ℕ) (f : ℕ → ℕ) (n : ℕ) :
    Completion (Poset A u) :=
  ⨆ i, ⨆ _ : f i = n, value A u i

theorem image_possible (p : Poset A u) (f : ℕ → ℕ) :
    possiblePoints (imageValue A u f) (cone p) = f '' ((p.stem : Set ℕ) ∪ p.pool) := by
  rw [← possible]
  ext n
  change cone p ⊓ imageValue A u f n ≠ ⊥ ↔ _
  constructor
  · intro pos
    unfold imageValue at pos
    obtain ⟨i,hi⟩ := positive_inf_join pos
    obtain ⟨h,h'⟩ := positive_inf_join hi
    exact ⟨i,h',h⟩
  rintro ⟨i,hi,rfl⟩ e
  have le : value A u i ≤ imageValue A u f (f i) :=
    le_iSup_of_le i (le_iSup_of_le rfl le_rfl)
  exact hi (bot_unique ((inf_le_inf_left _ le).trans_eq e))

theorem image_id (A : Set (Set ℕ)) (u : Set ℕ) :
    imageValue A u id = value A u := by
  funext n
  refine le_antisymm (iSup_le fun i => iSup_le fun h => ?_)
    (le_iSup_of_le n (le_iSup_of_le rfl le_rfl))
  exact le_of_eq (congrArg (value A u) (show i = n from h))

/-- An exceptional finite set lives in the target. A whole fibre need
not be small just because its image is finite. -/
def SmallTail (A : Set (Set ℕ)) (u : Set ℕ) (f : ℕ → ℕ) (s : Set ℕ) :=
  ∃ F : Set ℕ, F.Finite ∧ InIdeal A (u ∩ f ⁻¹' (s \ F))

theorem image_finite (h : SmallTail A u f s) :
    finiteOn (imageValue A u f) s = ⊤ := by
  obtain ⟨F,hF,hs⟩ := h
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  refine fun p _ => cone_le.mp ?_
  unfold finiteOn
  refine cone_le_iSup_iff.mpr (fun q _ => ?_)
  obtain ⟨r,hr,_,disj⟩ := avoid q hs
  obtain ⟨k,hk⟩ := (hF.union (r.stem.finite_toSet.image f)).bddAbove
  refine ⟨r,hr,k+1,le_iInf fun n => le_iInf fun hn => le_iInf fun ns => ?_⟩
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra h
  have hx : n ∈ possiblePoints (imageValue A u f) (cone r) := h
  rw [image_possible] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  have notin : f i ∉ F ∪ f '' (r.stem : Set ℕ) :=
    fun m => (Nat.not_succ_le_self k) (hn.trans (hk m))
  rcases hi with hi | hi
  · exact notin (Or.inr ⟨i,hi,rfl⟩)
  exact Set.disjoint_left.mp disj hi ⟨ns,fun m => notin (Or.inl m)⟩

theorem image_frequent (h : ¬ SmallTail A u f s) :
    finiteOn (imageValue A u f) s = ⊥ := by
  apply cone_dense.finiteOn_eq_bot
  rintro _ ⟨p,rfl⟩ hf
  rw [image_possible] at hf
  refine h ⟨_,hf,p.small.mono ?_⟩
  rintro i ⟨hi,hs,hn⟩
  exact ⟨hi,fun m => hn ⟨⟨i,Or.inr m,rfl⟩,hs⟩⟩

theorem image_finite_iff :
    finiteOn (imageValue A u f) s = ⊤ ↔ SmallTail A u f s := by
  refine ⟨fun h => ?_,image_finite⟩
  exact Classical.byContradiction fun n => top_ne_bot (h.symm.trans (image_frequent n))

theorem image_meets_iff :
    meetValue (imageValue A u f) s = ⊤ ↔ ¬ SmallTail A u f s := by
  rw [← compl_eq_bot,← finiteOn_eq]
  exact ⟨fun h n => bot_ne_top (h.symm.trans (image_finite n)),image_frequent⟩

theorem image_infinite_iff :
    InfiniteName (imageValue A u f) ↔ ¬ SmallTail A u f univ := by
  have e : checkSubset (Completion (Poset A u)) univ = ⊤ := by
    funext i
    simp [checkSubset]
  rw [← image_meets_iff,meetValue,e,inf_top_eq,infiniteValue_iff]

theorem smallTail_id :
    SmallTail A u id s ↔ InIdeal A (u ∩ s) := by
  constructor
  · rintro ⟨F,hF,h⟩
    refine (h.union (inIdeal_of_finite A hF)).mono ?_
    intro n hn
    by_cases p : n ∈ F
    · exact Or.inr p
    exact Or.inl ⟨hn.1,hn.2,p⟩
  intro h
  exact ⟨∅,finite_empty,h.mono (fun _ hn => ⟨hn.1,hn.2.1⟩)⟩

theorem finite_iff : finiteOn (value A u) s = ⊤ ↔ InIdeal A (u ∩ s) := by
  rw [← image_id,image_finite_iff,smallTail_id]

theorem meets_iff : meetValue (value A u) s = ⊤ ↔ ¬ InIdeal A (u ∩ s) := by
  rw [← image_id,image_meets_iff,smallTail_id]

theorem infinite_iff : InfiniteName (value A u) ↔ ¬ InIdeal A u := by
  rw [← image_id,image_infinite_iff,smallTail_id,inter_univ]

/-- A positive support yields an actual infinite name on that support.
The ground MAD family is not maximal in this Boolean completion. -/
theorem local_destruction (hu : ¬ InIdeal A u) :
    InfiniteName (value A u) ∧ (∀ n, n ∉ u → value A u n = ⊥) ∧
      ∀ s, InIdeal A s → finiteOn (value A u) s = ⊤ :=
  ⟨infinite_iff.mpr hu,fun _ h => supported h,fun _ h => finite_iff.mpr (h.mono inter_subset_right)⟩

theorem destroys (ha : MAD A) :
    InfiniteName (value A univ) ∧ (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ := by
  obtain ⟨hi,_,hm⟩ := local_destruction (ideal_proper_of_infinite_ad ha.1)
  exact ⟨hi,iInf_eq_top.mpr (fun a => hm _ (inIdeal_of_mem a.property))⟩

end InfinitaryCombinatorics.Forcing.MadMathias
