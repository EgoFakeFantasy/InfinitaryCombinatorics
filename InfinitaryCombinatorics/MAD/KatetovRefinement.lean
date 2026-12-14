import InfinitaryCombinatorics.MAD.KatetovCells

/-! A ZFC Katětov antichain of size 𝔠 below any given MAD family.
Hrušák–García Ferreira, Proposition 2.5. No hypothesis on 𝔰 or 𝔟. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

namespace KatetovCells

variable {A : Set (Set ℕ)} {F : CIndex → Cell A} {g : CIndex → ℕ → ℕ}

noncomputable def parts (F : CIndex → Cell A) (c : CIndex → CIndex)
    (k : CIndex) (a : Set ℕ) : Set (Set ℕ) := by
  classical
  exact if h : ∃ i, (F i).row = a ∧ c i = k then (F h.choose).parts else {a}

theorem kept (c : CIndex → CIndex) (k : CIndex) {a : Set ℕ}
    (h : ∀ i, (F i).row = a → c i ≠ k) : parts F c k a = {a} := by
  classical
  exact dif_neg (by rintro ⟨i,m,r⟩; exact h i m r)

theorem parts_maximal (ha : MAD A) (F : CIndex → Cell A) (c : CIndex → CIndex)
    (k : CIndex) (a : Set ℕ) (h : a ∈ A) : MaximalOn (parts F c k a) a := by
  classical
  unfold parts
  split
  · rename_i hit
    exact (congrArg (MaximalOn (F hit.choose).parts) hit.choose_spec.1).mp (F hit.choose).maximal
  exact KatetovSum.singleton_maximal (ha.1.2.1 _ h)

variable (ok : ∀ i, Step (Earlier F i) (g i) (F i))
include ok

theorem unique_row : Function.Injective (fun i => (F i).row) := by
  intro i j h
  rcases lt_trichotomy i j with l | e | l
  · exact ((ok j).1 ⟨i,l⟩).1 h.symm |>.elim
  · exact e
  exact ((ok i).1 ⟨j,l⟩).1 h |>.elim

theorem active (c : CIndex → CIndex) (i : CIndex) :
    parts F c (c i) (F i).row = (F i).parts := by
  classical
  have h : ∃ j, (F j).row = (F i).row ∧ c j = c i := ⟨i,rfl,rfl⟩
  unfold parts
  rw [dif_pos h,unique_row ok h.choose_spec.1]

theorem old_small (c : CIndex → CIndex) (k i : CIndex) (p : Set ℕ) (m : p ∈ (F i).parts) :
    InIdeal (refinement A (parts F c k)) p := by
  by_cases h : c i = k
  · subst k
    exact inIdeal_of_mem (mem_refinement.mpr ⟨_,(F i).mem,(active ok c i).symm ▸ m⟩)
  have keep : parts F c k (F i).row = {(F i).row} :=
    kept c k (fun j e => (unique_row ok e).symm ▸ h)
  have hm : (F i).row ∈ refinement A (parts F c k) :=
    mem_refinement.mpr ⟨_,(F i).mem,keep.symm ▸ mem_singleton _⟩
  exact (inIdeal_of_mem hm).mono ((F i).maximal.2.1 _ m)

/-- Every earlier part is small for every colour. For a fresh protector,
its row stays unsplit at all colours other than the target, even when
the protector equals this very stage's active cell. -/
theorem separates (ha : MAD A) (c : CIndex → CIndex) (i k : CIndex) (ne : c i ≠ k) :
    ¬ KatetovMap (generatedIdeal (refinement A (parts F c k)))
      (generatedIdeal (refinement A (parts F c (c i)))) (g i) := by
  obtain ⟨s,hs,kill⟩ := (ok i).2
  have small : InIdeal (refinement A (parts F c k)) s := by
    apply hs _ (fun j => old_small ok c k j.val)
    intro hm fresh
    have e : parts F c k (F i).keep = {(F i).keep} := by
      apply kept
      intro j eq
      rcases lt_trichotomy j i with l | rfl | l
      · exact (fresh ⟨j,l⟩ eq).elim
      · exact ne
      exact (((ok j).1 ⟨i,l⟩).2 eq).elim
    exact inIdeal_of_mem (mem_refinement.mpr ⟨_,hm,e.symm ▸ mem_singleton _⟩)
  intro red
  apply kill _ (refinement_ad ha.1.2 (parts_maximal ha F c (c i))) _ (red s small)
  exact fun _ h => mem_refinement.mpr ⟨_,(F i).mem,(active ok c i).symm ▸ h⟩

end KatetovCells

/-- Proposition 2.5. The whole antichain literally refines the starting
family. Each pair fails ordinary Katětov comparison in both directions. -/
theorem katetov_antichain_below {B : Set (Set ℕ)} (hb : MAD B) :
    ∃ E : Set (Set (Set ℕ)), #E = 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ U ∈ E, MAD U ∧ #U = 𝔠 ∧ RowRefines U B ∧
        Katetov (generatedIdeal U) (generatedIdeal B) := by
  classical
  obtain ⟨A,ha,card,ref⟩ := KatetovSum.wide hb
  have eq : #CIndex = 𝔠 := mk_ord_toType _
  have sz : #(CIndex × (ℕ → ℕ)) = 𝔠 := by
    rw [mk_prod,eq]
    simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0,mul_eq_self aleph0_le_continuum]
  obtain ⟨q⟩ := Cardinal.eq.mp (eq.trans sz.symm)
  let c (i) := (q i).1
  let g (i) := (q i).2
  obtain ⟨F,ok⟩ := KatetovCells.recursion ha card g
  let P := KatetovCells.parts F c
  let U (k) := refinement A (P k)
  have not_le (j k) (ne : j ≠ k) : ¬ Katetov (generatedIdeal (U j)) (generatedIdeal (U k)) := by
    rintro ⟨f,hf⟩
    obtain ⟨i,h⟩ := q.surjective (k,f)
    have ck : c i = k := congrArg Prod.fst h
    have gf : g i = f := congrArg Prod.snd h
    apply KatetovCells.separates ok ha c i j (ck.symm ▸ ne.symm)
    rw [ck,gf]
    exact hf
  have inj : Function.Injective U := by
    intro j k h
    by_contra ne
    apply not_le j k ne
    rw [h]
    exact Katetov.refl _
  refine ⟨range U,(mk_range_eq U inj).trans eq,?_,?_⟩
  · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ ne
    have h : j ≠ k := fun e => ne (congrArg U e)
    exact ⟨not_le j k h,not_le k j h.symm⟩
  rintro _ ⟨k,rfl⟩
  have hm := KatetovCells.parts_maximal ha F c k
  have mad := refinement_mad ha hm
  have r := (refinement_rows hm).trans ref
  exact ⟨mad,le_antisymm (spectrum_bounds ⟨_,mad,rfl⟩).2
    (card.ge.trans (refinement_card_ge ha.1.2 hm)),r,id,r.identity hb⟩

end InfinitaryCombinatorics.MADTheory
