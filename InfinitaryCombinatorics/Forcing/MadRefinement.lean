import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.MAD.Extension

/-!
# Preserving the maximality of an old refinement

The Boolean-valued analogue of `MADTheory.refinement_orthogonal`.
The conditions in the two implications are the same, and the inner
families are tested on their own carriers. No generic extension,
cardinal preservation, or iteration hypothesis is needed.
-/
namespace InfinitaryCombinatorics.Forcing
open Set MADTheory
variable {B : Type} [CompleteBooleanAlgebra B] {p : B}
  {A : Set (Set ℕ)} {s t : Set ℕ}

/-- Below p, every name meeting the carrier infinitely often also meets
some member infinitely often. The member is allowed to depend on the
generic. The ground AD property is a separate hypothesis. -/
def PreservesOn (p : B) (A : Set (Set ℕ)) (s : Set ℕ) : Prop :=
  ∀ v : ℕ → B, p ⊓ meetValue v s ≤ ⨆ a : A, meetValue v a.val

theorem meetValue_univ (v : ℕ → B) : meetValue v univ = infiniteValue v := by
  have e : checkSubset B univ = ⊤ := by funext n; simp [checkSubset]
  rw [meetValue,e,inf_top_eq]

theorem meetValue_trace (v : ℕ → B) (s t : Set ℕ) :
    meetValue (v ⊓ checkSubset B s) t = meetValue v (s ∩ t) := by
  have e : checkSubset B s ⊓ checkSubset B t = checkSubset B (s ∩ t) := by
    funext n
    by_cases h : n ∈ s <;> by_cases k : n ∈ t <;> simp [checkSubset,h,k]
  rw [meetValue,inf_assoc,e,meetValue]

theorem PreservesOn.mono (h : PreservesOn p A s) {q : B} (l : q ≤ p) :
    PreservesOn q A s :=
  fun v => (inf_le_inf_right _ l).trans (h v)

theorem preservesOn_iff_no_escape :
    PreservesOn p A s ↔ ∀ v : ℕ → B,
      (p ⊓ meetValue v s) ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ := by
  unfold PreservesOn
  refine forall_congr' fun v => ?_
  rw [← disjoint_iff,← le_compl_iff_disjoint_right,compl_iInf]
  simp only [finiteOn_eq,compl_compl]

/-- Converting an arbitrary name to a globally infinite one requires
filling only the part on which the original name is finite. -/
theorem preservesOn_iff_global :
    PreservesOn p A univ ↔ ∀ v : ℕ → B, InfiniteName v →
      p ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ := by
  constructor
  · intro h v hv
    simpa only [meetValue_univ,infiniteValue_iff.mpr hv,inf_top_eq] using
      preservesOn_iff_no_escape.mp h v
  intro h v
  let c := (infiniteValue v)ᶜ
  let w := fun n => v n ⊔ c
  have hc : infiniteValue (fun _ : ℕ => c) = c := by
    apply le_antisymm
    · exact iInf_le_of_le 0 (iSup_le fun _ => iSup_le fun _ => le_rfl)
    · exact le_iInf fun i => le_iSup_of_le i (le_iSup_of_le le_rfl le_rfl)
  have hw : InfiniteName w := by
    rw [← infiniteValue_iff]
    exact (infiniteValue_union v (fun _ => c)).trans
      (by rw [hc]; exact sup_compl_eq_top)
  have h₁ := h w hw
  rw [← disjoint_iff,← le_compl_iff_disjoint_right,compl_iInf] at h₁
  simp only [finiteOn_eq,compl_compl] at h₁
  have h₂ : p ≤ (⨆ a : A, meetValue v a.val) ⊔ c := by
    refine h₁.trans (iSup_le fun a => ?_)
    refine le_trans ?_ (sup_le_sup (le_iSup (fun b : A => meetValue v b.val) a)
      hc.le)
    unfold meetValue
    rw [← infiniteValue_union]
    apply infiniteValue_mono
    intro n
    change (v n ⊔ c) ⊓ checkSubset B a.val n ≤ (v n ⊓ checkSubset B a.val n) ⊔ c
    rw [inf_sup_right]
    exact sup_le_sup le_rfl inf_le_left
  rw [meetValue_univ]
  refine (inf_le_inf_right _ h₂).trans ?_
  rw [inf_sup_right,show c ⊓ infiniteValue v = ⊥ from compl_inf_eq_bot,sup_bot_eq]
  exact inf_le_left

theorem preservesOn_top_iff :
    PreservesOn (⊤ : B) A univ ↔
      ∀ v : ℕ → B, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  simp only [preservesOn_iff_global,top_inf_eq]

/-- A surviving refinement cannot conceal loss of the skeleton or of a
single fibre. For necessity, restrict the test name to one old carrier:
the other carriers have only finite intersection with it. -/
theorem preservesOn_refinement_iff {P : Set ℕ → Set (Set ℕ)}
    (ha : ADFamily A) (hs : ∀ a ∈ A, ∀ b ∈ P a, b ⊆ a) :
    PreservesOn p (refinement A P) univ ↔
      PreservesOn p A univ ∧ ∀ a ∈ A, PreservesOn p (P a) a := by
  constructor
  · intro h
    constructor
    · intro v
      refine (h v).trans (iSup_le fun b => ?_)
      obtain ⟨a,hm,hb⟩ := mem_refinement.mp b.property
      exact le_iSup_of_le ⟨a,hm⟩ (meetValue_mono (hs a hm b.val hb))
    · intro a hm v
      have hit := h (v ⊓ checkSubset B a)
      rw [meetValue_trace,inter_univ] at hit
      refine hit.trans (iSup_le fun b => ?_)
      obtain ⟨d,hd,hb⟩ := mem_refinement.mp b.property
      rw [meetValue_trace]
      by_cases e : d = a
      · subst d
        exact le_iSup_of_le ⟨b.val,hb⟩ (meetValue_mono inter_subset_right)
      have hf : (a ∩ b.val).Finite := (ha.2 _ hm _ hd (Ne.symm e)).subset
        (inter_subset_inter_right _ (hs d hd _ hb))
      rw [meetValue_finite hf]
      exact bot_le
  · rintro ⟨h,hl⟩ v
    refine (le_inf inf_le_left (h v)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun a => (hl a.val a.property v).trans (iSup_le fun b => ?_)
    exact le_iSup_of_le ⟨b.val,mem_refinement.mpr ⟨a.val,a.property,b.property⟩⟩ le_rfl

/-- If finitely many members already account for the carrier modulo
finite, even a new name cannot escape them. -/
theorem preservesOn_of_small (h : InIdeal A s) : PreservesOn p A s := by
  apply preservesOn_iff_no_escape.mpr
  intro v
  have l : (⨅ a : A, finiteOn v a.val) ≤ finiteOn v s :=
    finiteOn_ideal h (fun a ha => iInf_le_of_le ⟨a,ha⟩ le_rfl)
  rw [finiteOn_eq] at l
  exact bot_unique ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans l)).trans
    inf_compl_eq_bot.le)

theorem preservesOn_finite (ha : MaximalOn A s) (hf : A.Finite) :
    PreservesOn p A s := by
  refine preservesOn_of_small ⟨A,hf,Subset.rfl,?_⟩
  by_contra h
  obtain ⟨a,hm,hi⟩ := ha.2.2 (s \ ⋃ t ∈ A, t) diff_subset h
  exact hi (finite_empty.subset fun x hx => hx.1.2 (mem_iUnion₂.mpr ⟨a,hm,hx.2⟩))

/-- No separate preservation burden for finite local maximal families.
No uniform finite upper bound over the different fibres is assumed. -/
theorem preservesOn_finite_refinement {P : Set ℕ → Set (Set ℕ)}
    (ha : ADFamily A) (hp : ∀ a ∈ A, MaximalOn (P a) a)
    (hf : ∀ a ∈ A, (P a).Finite) :
    PreservesOn p (refinement A P) univ ↔ PreservesOn p A univ := by
  rw [preservesOn_refinement_iff ha (fun a h => (hp a h).2.1)]
  exact and_iff_left (fun a h => preservesOn_finite (hp a h) (hf a h))

private theorem meetValue_le_of_tail (v : ℕ → B) (a : Set ℕ) (k : ℕ)
    {b : B} (h : ∀ i ≥ k, i ∈ a → v i ≤ b) : meetValue v a ≤ b := by
  refine iInf_le_of_le k (iSup_le fun i => iSup_le fun hi => ?_)
  by_cases hm : i ∈ a
  · exact inf_le_of_left_le (h _ hi hm)
  simp [checkSubset,hm]

private theorem le_meetValue_of_tail (v : ℕ → B) (a : Set ℕ)
    {b : B} (h : ∀ k : ℕ, ∀ z : B, (∀ i ≥ k, i ∈ a → v i ≤ z) → b ≤ z) :
    b ≤ meetValue v a := by
  refine le_iInf fun k => h k _ fun i hi hm => ?_
  refine le_iSup_of_le i (le_iSup_of_le hi ?_)
  simp [checkSubset,hm]

/-- Reindexing by any injection preserves the value of infinitely many
hits, even when the map is not increasing. Both tail cutoffs matter. -/
theorem meetValue_image {f : ℕ → ℕ} (hi : Function.Injective f)
    (v : ℕ → B) (a : Set ℕ) : meetValue (v ∘ f) a = meetValue v (f '' a) := by
  apply le_antisymm
  · refine le_meetValue_of_tail _ _ fun k z h => ?_
    have fin : (f ⁻¹' Iio k).Finite := (finite_Iio k).preimage hi.injOn
    obtain ⟨m,hm⟩ := fin.bddAbove
    refine meetValue_le_of_tail _ _ (m+1) fun i l hia =>
      h _ ?_ (mem_image_of_mem f hia)
    exact le_of_not_gt fun h' => Nat.not_succ_le_self m (l.trans (hm h'))
  · refine le_meetValue_of_tail _ _ fun k z h => ?_
    obtain ⟨m,hm⟩ := ((finite_Iio k).image f).bddAbove
    refine meetValue_le_of_tail _ _ (m+1) ?_
    rintro _ l ⟨i,hia,rfl⟩
    exact h _ (le_of_not_gt fun h' =>
      Nat.not_succ_le_self m (l.trans (hm (mem_image_of_mem f h')))) hia

theorem preservesOn_image_iff {f : ℕ → ℕ} (hi : Function.Injective f) :
    PreservesOn p (Set.image f '' A) (f '' s) ↔ PreservesOn p A s := by
  classical
  constructor
  · intro h v
    let w := v ∘ Function.invFun f
    have e : w ∘ f = v := funext fun i => congrArg v (Function.leftInverse_invFun hi i)
    have he (a : Set ℕ) : meetValue w (f '' a) = meetValue v a := by
      rw [← meetValue_image hi,e]
    rw [← he]
    refine (h w).trans (iSup_le ?_)
    rintro ⟨_,a,ha,rfl⟩
    exact le_iSup_of_le ⟨a,ha⟩ (he a).le
  · intro h v
    rw [← meetValue_image hi]
    refine (h (v ∘ f)).trans (iSup_le fun a => ?_)
    exact le_iSup_of_le ⟨f '' a.val,mem_image_of_mem _ a.property⟩
      (meetValue_image hi v a.val).le

end InfinitaryCombinatorics.Forcing
