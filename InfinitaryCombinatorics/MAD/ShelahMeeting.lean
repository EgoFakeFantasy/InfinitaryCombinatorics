import InfinitaryCombinatorics.MAD.ShelahTower
import InfinitaryCombinatorics.MAD.Abundance

/-!
# Shelah's completely separable MAD theorem from P(𝔟,𝔰)

Guzmán, Definition 28 and Theorem 30. The input is formulated
with sets of indices and their actual ordinal order types. The
output is literal containment in every positive set, not just
containment modulo finite and not merely a set hitting the target.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

def OT (Y : Set SIndex) := Ordinal.type ((· < ·) : Y → Y → Prop)

/-- The index order is exactly the initial ordinal of 𝔰. Rows
below ω can be taken empty. The successful i must be **below**
the supremum of Y, expressed by a strictly larger member of Y. -/
def HasP : Prop :=
  ∃ R : SIndex → Set SIndex, (∀ i, R i ⊆ Iio i) ∧
    (∀ i, (Iio i).Infinite → OT (R i) = ω) ∧
    ∀ Y : Set SIndex, OT Y = boundingNumber.ord →
      ∃ i, (∃ j ∈ Y, i < j) ∧ (R i ∩ Y).Infinite

theorem HasP.rows (p : HasP) : ∃ U, Meeting U := by
  obtain ⟨R,h,v,d⟩ := p
  have get (i : SIndex) : ∃ u : ℕ → SIndex,
      (Iio i).Infinite → StrictMono u ∧ range u = R i := by
    by_cases w : (Iio i).Infinite
    · have e : Ordinal.type ((· < ·) : ℕ → ℕ → Prop) =
          Ordinal.type ((· < ·) : R i → R i → Prop) :=
        Ordinal.type_nat_lt.trans (v i w).symm
      obtain ⟨f⟩ := Ordinal.type_eq.mp e
      refine ⟨fun n => (f n).val,fun _ => ⟨fun _ _ l => f.map_rel_iff.mpr l,?_⟩⟩
      apply Subset.antisymm (range_subset_iff.mpr fun n => (f n).property)
      intro y hy
      obtain ⟨n,k⟩ := f.surjective ⟨y,hy⟩
      exact ⟨n,congrArg Subtype.val k⟩
    exact ⟨fun _ => i,fun n => (w n).elim⟩
  choose U u using get
  refine ⟨U,fun X m => ?_⟩
  have mono : StrictMono (fun j => (⟨X j,mem_range_self j⟩ : range X)) := fun _ _ l => m l
  have sur : Function.Surjective (fun j => (⟨X j,mem_range_self j⟩ : range X)) := by
    rintro ⟨_,j,rfl⟩
    exact ⟨j,rfl⟩
  have z : OT (range X) = boundingNumber.ord :=
    (mono.orderIsoOfSurjective _ sur).toRelIsoLT.ordinalType_congr.symm.trans
      (Ordinal.type_toType _)
  obtain ⟨i,⟨_,⟨j,rfl⟩,l⟩,w⟩ := d _ z
  obtain ⟨e,t⟩ := u i (w.mono (inter_subset_left.trans (h i)))
  exact ⟨i,⟨e,fun n => h i (t ▸ mem_range_self n)⟩,⟨j,l⟩,by rwa [t]⟩

theorem shelah_extension (bs : boundingNumber < R0.splittingNumber) (p : HasP)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨U,u⟩ := p.rows
  obtain ⟨σ⟩ := Scheme.exists_scheme bs u
  obtain ⟨A,l,e⟩ := scheme_extension σ hb hc
  exact ⟨A,l,e,e.mad,e.card⟩

theorem shelah_theorem30 (a : almostDisjointnessNumber < R0.splittingNumber) (p : HasP) :
    ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨B,h,c⟩ := countable_seed
  obtain ⟨A,_,v⟩ := shelah_extension
    (boundingNumber_le_almostDisjointnessNumber.trans_lt a) p h c
  exact ⟨A,v⟩

/-- The other comparison of 𝔞 and 𝔰 is the repository's
independent Mildenberger–Raghavan–Steprāns construction. -/
theorem complete_under_P (p : almostDisjointnessNumber < R0.splittingNumber → HasP)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  rcases lt_or_ge almostDisjointnessNumber R0.splittingNumber with h | h
  · exact shelah_extension (boundingNumber_le_almostDisjointnessNumber.trans_lt h) (p h) hb hc
  obtain ⟨A,l,e⟩ := completely_separable_extension_of_s_le_a h hb hc
  exact ⟨A,l,e,e.mad,e.card⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
