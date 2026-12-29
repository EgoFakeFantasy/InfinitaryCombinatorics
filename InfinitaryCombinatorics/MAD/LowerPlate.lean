import InfinitaryCombinatorics.MAD.FirstLimitPlate
import InfinitaryCombinatorics.PCF.RegularGuessing

/-!
# Reading the one-row principle on smaller initial ordinals

A successful row lies strictly before a point of the test. Consequently
restriction to an initial ordinal preserves the time bound. No regularity
is needed for either the meeting family or the timed list read this way.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal
variable {μ : Cardinal.{0}}

theorem sample_aleph_one {X : Type} [LinearOrder X] [WellFoundedLT X]
    {W : Set X} (many : ℵ₁ ≤ #W) :
    ∃ V ⊆ W, Ordinal.type ((· < ·) : V → V → Prop) = (ℵ₁ : Cardinal.{0}).ord := by
  let I := Point (ℵ₁ : Cardinal.{0})
  have ord : Ordinal.type ((· < ·) : I → I → Prop) ≤
      Ordinal.type ((· < ·) : W → W → Prop) :=
    (Ordinal.type_toType _).trans_le ((ord_le_ord.mpr many).trans (ord_le_type _))
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp ord
  let f (i : I) := (e i).val
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  exact ⟨range f,range_subset_iff.mpr (fun i => (e i).property),
    (mono.orderIso f).toRelIsoLT.ordinalType_congr.symm.trans (Ordinal.type_toType _)⟩

theorem HasP.lower_rows (p : HasP) (b : boundingNumber = ℵ₁)
    (low : ℵ₁ ≤ μ) (high : μ ≤ R0.splittingNumber) :
    ∃ D : Point μ → Set (Point μ), (∀ i, #(D i) = ℵ₀) ∧
      ∀ X : Set (Point μ), Ordinal.type ((· < ·) : X → X → Prop) = (ℵ₁ : Cardinal.{0}).ord →
        ∃ i, (∃ t ∈ X, i < t) ∧ #(D i ∩ X : Set (Point μ)) = ℵ₀ := by
  classical
  have ord : Ordinal.type ((· < ·) : Point μ → Point μ → Prop) ≤
      Ordinal.type ((· < ·) : SIndex → SIndex → Prop) :=
    (Ordinal.type_toType _).trans_le ((ord_le_ord.mpr high).trans_eq (Ordinal.type_toType _).symm)
  obtain ⟨e⟩ := Ordinal.type_le_iff.mp ord
  have mono : StrictMono e := fun _ _ h => e.lt_iff_lt.mpr h
  obtain ⟨R,below,shape,hit⟩ := p
  obtain ⟨T,card⟩ := le_mk_iff_exists_set.mp (show ℵ₀ ≤ #(Point μ) from
    (aleph0_lt_aleph_one.le.trans low).trans_eq (mk_ord_toType _).symm)
  let F (i : Point μ) := e ⁻¹' R (e i)
  let D (i : Point μ) := if #(F i) = ℵ₀ then F i else T
  refine ⟨D,?_,?_⟩
  · intro i
    unfold D
    split
    · assumption
    exact card
  intro X ot
  have test : OT (e '' X) = boundingNumber.ord := by
    rw [b]
    exact (StrictMonoOn.orderIso e X (mono.strictMonoOn X)).toRelIsoLT.ordinalType_congr.symm.trans ot
  obtain ⟨j,⟨_,⟨t,ht,rfl⟩,lt⟩,inf⟩ := hit _ test
  obtain ⟨i,rfl⟩ := e.mem_range_of_rel lt
  have size : #(R (e i)) = ℵ₀ :=
    (congrArg Ordinal.card (shape (e i)
      (inf.mono (inter_subset_left.trans (below _))))).trans Ordinal.card_omega0
  have sub : R (e i) ∩ (e '' X) ⊆ e '' (F i ∩ X) := by
    rintro _ ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hy,hx⟩,rfl⟩
  have large : ℵ₀ ≤ #(F i ∩ X : Set (Point μ)) :=
    (aleph0_le_mk_set.mpr inf).trans ((mk_le_mk_of_subset sub).trans mk_image_le)
  have small : #(F i) ≤ ℵ₀ := (mk_preimage_of_injective _ _ mono.injective).trans_eq size
  have eq := le_antisymm small (large.trans (mk_le_mk_of_subset inter_subset_left))
  refine ⟨i,⟨t,ht,mono.lt_iff_lt.mp lt⟩,?_⟩
  rw [show D i = F i from ite_eq_left eq]
  exact le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans small) large

theorem HasP.lower_timed (p : HasP) (b : boundingNumber = ℵ₁)
    (low : ℵ₁ ≤ μ) (high : μ ≤ R0.splittingNumber) : TimedG μ := by
  obtain ⟨D,size,hit⟩ := p.lower_rows b low high
  refine ⟨D,univ,size,IsClub.univ,?_⟩
  intro γ _ _ X co ot
  obtain ⟨i,⟨t,ht,lt⟩,many⟩ := hit X ot
  exact ⟨i,lt.trans (co.1 ht),many⟩

theorem HasP.lower_meeting (p : HasP) (b : boundingNumber = ℵ₁)
    (low : ℵ₁ ≤ μ) (high : μ ≤ R0.splittingNumber) : ShelahGuessing.H ℵ₁ μ := by
  obtain ⟨D,size,hit⟩ := p.lower_rows b low high
  refine ⟨range D,mk_range_le.trans_eq (mk_ord_toType _),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact size i
  intro X many
  obtain ⟨V,sub,ot⟩ := sample_aleph_one many.ge
  obtain ⟨i,_,eq⟩ := hit _ ot
  exact ⟨D i,mem_range_self i,le_antisymm
    ((mk_le_mk_of_subset inter_subset_left).trans_eq (size _))
    (eq.ge.trans (mk_le_mk_of_subset (inter_subset_inter_right _ sub)))⟩

theorem HasP.lower_pr (p : HasP) (b : boundingNumber = ℵ₁)
    (low : ℵ₁ ≤ μ) (high : μ < R0.splittingNumber) :
    ShelahGuessing.Pr (Order.succ μ) ℵ₁ :=
  (timedG_succ.mp (p.lower_timed b (low.trans (Order.lt_succ μ).le)
    (Order.succ_le_of_lt high))).pr low (p.lower_meeting b low high.le)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
