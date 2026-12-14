import InfinitaryCombinatorics.MAD.OmegaStar
import InfinitaryCombinatorics.Invariants.Cofinality

/-!
# The internal pseudointersection number of a free ultrafilter

Guzmán, Hrušák, Rodrigues, Todorčević and Tomita, arXiv:2004.08760,
§3, immediately before Theorem 3.1. The lower bound in the definition must
belong to the *same* ultrafilter, not just be infinite. In particular the
minimum may be countable. We also record regularity, the bound by splitting
and the decreasing chain form used to compare the two conventions.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set Cardinal Filter Invariants

variable {p : FreeUltra} {F : Set (Set ℕ)}

/-- An internal pseudointersection of a family of sets. -/
def Bounds (p : FreeUltra) (F : Set (Set ℕ)) : Prop :=
  ∃ b ∈ p.val, ∀ a ∈ F, AlmostSubset b a

def Unbounded (p : FreeUltra) (F : Set (Set ℕ)) : Prop :=
  (∀ a ∈ F, a ∈ p.val) ∧ ¬ p.Bounds F

/-- 𝔭(U) in the convention of §3. -/
noncomputable def pseudoNumber (p : FreeUltra) : Cardinal :=
  minimumSize p.Unbounded

/-- A splitting family gives an obstruction even to *external*
pseudointersections, by orienting each test into this particular U. -/
theorem orient (p : FreeUltra) {S : Set (Set ℕ)} (hs : R0.Splitting S) :
    ∃ F, p.Unbounded F ∧ #F ≤ #S ∧ ¬ ∃ b, PseudoIntersection F b := by
  classical
  have step (s : Set ℕ) : ∃ t ∈ p.val, t = s ∨ t = sᶜ := by
    by_cases h : s ∈ p.val
    · exact ⟨s,h,Or.inl rfl⟩
    exact ⟨sᶜ,Ultrafilter.compl_mem_iff_notMem.mpr h,Or.inr rfl⟩
  choose f hf ho using step
  have no : ¬ ∃ b, PseudoIntersection (f '' S) b := by
    rintro ⟨b,hb,hsub⟩
    obtain ⟨s,hm,hsp⟩ := hs b hb
    have h := hsub (f s) (mem_image_of_mem _ hm)
    rcases ho s with e | e
    · rw [e] at h
      exact hsp.2 h
    · rw [e] at h
      exact hsp.1 (h.subset fun _ hx => ⟨hx.1,fun hn => hn hx.2⟩)
  refine ⟨f '' S,⟨forall_mem_image.mpr fun s _ => hf s,?_⟩,mk_image_le,no⟩
  rintro ⟨b,hb,hs'⟩
  exact no ⟨b,infinite (p := p) hb,hs'⟩

theorem pseudoNumber_attained (p : FreeUltra) :
    ∃ F, p.Unbounded F ∧ #F = p.pseudoNumber := by
  obtain ⟨F,hF,_⟩ := p.orient R0.splitting_univ
  exact minimumSize_attained ⟨F,hF⟩

theorem pseudoNumber_le_splitting (p : FreeUltra) : p.pseudoNumber ≤ R0.splittingNumber := by
  obtain ⟨S,hs,he⟩ := R0.exists_minimal_splitting
  obtain ⟨F,hF,hc,_⟩ := p.orient hs
  exact (minimumSize_le hF).trans (hc.trans he.le)

theorem pseudoNumber_le_continuum (p : FreeUltra) : p.pseudoNumber ≤ 𝔠 := by
  obtain ⟨F,_,he⟩ := p.pseudoNumber_attained
  rw [← he]
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le F

theorem aleph0_le_pseudoNumber (p : FreeUltra) : ℵ₀ ≤ p.pseudoNumber := by
  obtain ⟨F,hF,he⟩ := p.pseudoNumber_attained
  rw [← he]
  refine le_of_not_gt fun h => hF.2 ⟨⋂ a ∈ F, a,?_,fun a ha => ?_⟩
  · exact (biInter_mem (lt_aleph0_iff_set_finite.mp h)).mpr hF.1
  exact almostSubset_of_subset (iInter₂_subset a ha)

theorem bounds_of_lt (hi : ∀ a ∈ F, a ∈ p.val) (hc : #F < p.pseudoNumber) :
    p.Bounds F :=
  Classical.byContradiction fun hn =>
    hc.not_ge (minimumSize_le (P := p.Unbounded) ⟨hi,hn⟩)

theorem bounds_of_index {ι : Type} (p : FreeUltra) {f : ι → Set ℕ}
    (hf : ∀ i, f i ∈ p.val) (hc : #ι < p.pseudoNumber) :
    ∃ b ∈ p.val, ∀ i, AlmostSubset b (f i) := by
  obtain ⟨b,hb,hs⟩ := bounds_of_lt (p := p) (F := range f)
    (forall_mem_range.mpr hf) (mk_range_le.trans_lt hc)
  exact ⟨b,hb,fun i => hs _ (mem_range_self i)⟩

theorem pseudoNumber_regular (p : FreeUltra) : p.pseudoNumber.IsRegular := by
  refine ⟨p.aleph0_le_pseudoNumber,le_of_not_gt fun h => ?_⟩
  obtain ⟨F,hF,he⟩ := p.pseudoNumber_attained
  obtain ⟨S,hs,D,hd,hcov⟩ := Relational.small_pieces he p.aleph0_le_pseudoNumber
  have pick (i : S) : p.Bounds (D i ∩ F) :=
    bounds_of_lt (fun a ha => hF.1 a ha.2)
      ((mk_le_mk_of_subset inter_subset_left).trans_lt (hd i))
  unfold Bounds at pick
  choose f hf hg using pick
  obtain ⟨b,hb,hh⟩ := p.bounds_of_index hf (hs.trans_lt h)
  refine hF.2 ⟨b,hb,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := hcov a ha
  exact (hh i).trans (hg i a ⟨hi,ha⟩)

theorem p_point_iff (p : FreeUltra) :
    ℵ₀ < p.pseudoNumber ↔ ∀ F : Set (Set ℕ), F.Countable →
      (∀ a ∈ F, a ∈ p.val) → p.Bounds F := by
  refine ⟨fun h F hc hi => bounds_of_lt hi ((le_aleph0_iff_set_countable.mpr hc).trans_lt h),?_⟩
  intro step
  obtain ⟨F,hF,he⟩ := p.pseudoNumber_attained
  exact lt_of_not_ge fun h => hF.2 (step F (le_aleph0_iff_set_countable.mp (he.trans_le h)) hF.1)

end InfinitaryCombinatorics.FreeUltra
