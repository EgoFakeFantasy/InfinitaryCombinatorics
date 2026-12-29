import InfinitaryCombinatorics.MAD.CalibreSupport
import InfinitaryCombinatorics.MAD.ModuloAnalyticMap
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# Localizing a map using calibre of its source

Restriction commutes with adjoining generators. Dropping the generators
that become small gives the ordinary support theorem on a restricted base.
A countable total support then permits thinning the domain while keeping
the original map and positivity for the full generated ideal.
-/

namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal Invariants MeasureTheory

theorem SetIdeal.FSigma.localize {J : SetIdeal ℕ} (hf : FSigma J) (Z : Set ℕ) :
    FSigma (J.localize (· ∈ Z)) := by
  obtain ⟨c,hc,cut⟩ := MADTheory.continuous_trace_code
    (show Continuous (fun d : ℕ → Bool => d) from continuous_id) Z
  have eq : codes (J.localize (· ∈ Z)) = c ⁻¹' J.codes := by
    ext d
    change J.Small (· ∈ ({n | d n = true} ∩ Z : Set ℕ)) ↔
      J.Small (· ∈ {n | c d n = true})
    rw [cut d]
  obtain ⟨F,closed,cov⟩ := hf
  exact ⟨fun n => c ⁻¹' F n,fun n => (closed n).preimage hc,by rw [eq,cov,preimage_iUnion]⟩

namespace MADTheory

section Restriction
variable {X : Type*} {J : SetIdeal X} {A : Set (Set X)}

theorem generatedMod_localize (J : SetIdeal X) (A : Set (Set X)) (Z : Set X) :
    (generatedMod J A).localize (· ∈ Z) = generatedMod (J.localize (· ∈ Z)) A := by
  apply PcfProject.Ideal.ext
  intro p
  let s := {x | p x}
  refine (generatedMod_small J A (s ∩ Z)).trans (Iff.trans ?_
    (generatedMod_small (J.localize (· ∈ Z)) A s).symm)
  refine exists_congr fun F => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have eq : (s ∩ Z) \ ⋃₀ F = (s \ ⋃₀ F) ∩ Z := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  change J.Small (· ∈ ((s ∩ Z) \ ⋃₀ F : Set X)) ↔ J.Small (· ∈ ((s \ ⋃₀ F) ∩ Z : Set X))
  rw [eq]

theorem ADMod.localize_active (ha : ADMod J A) (Z : Set X) :
    ADMod (J.localize (· ∈ Z)) {a ∈ A | Positive (J.localize (· ∈ Z)) a} :=
  adMod_active_of_pairwise fun _ h _ h' ne =>
    J.subset_small (ha.2 _ h _ h' ne) fun _ m => m.1

theorem supportMod_localize (J : SetIdeal X) (A : Set (Set X)) (Z s : Set X) :
    supportMod (J.localize (· ∈ Z)) A s = supportMod J A (s ∩ Z) := by
  ext a
  change (a ∈ A ∧ ¬ J.Small (· ∈ ((s ∩ a) ∩ Z : Set X))) ↔
    (a ∈ A ∧ ¬ J.Small (· ∈ ((s ∩ Z) ∩ a : Set X)))
  rw [inter_right_comm]

end Restriction

variable {Y : Type} {J : SetIdeal ℕ} {A : Set (Set ℕ)} {K : SetIdeal Y}
  {g : ℕ → Y} {κ : Cardinal.{0}} {Z : Set ℕ}

/-- Only the traces within Z are counted. -/
def pullbackSupportOn (J : SetIdeal ℕ) (A : Set (Set ℕ)) (K : SetIdeal Y)
    (g : ℕ → Y) (Z : Set ℕ) : Set (Set ℕ) :=
  ⋃ s : {s : Set Y // K.Small (· ∈ s)}, supportMod J A ((g ⁻¹' s.val) ∩ Z)

theorem pullbackSupportOn_eq :
    pullbackSupportOn J A K g Z =
      pullbackSupport (J.localize (· ∈ Z)) {a ∈ A | Positive (J.localize (· ∈ Z)) a} K g := by
  ext a
  rw [pullbackSupportOn,mem_iUnion,mem_pullbackSupport_iff]
  simp_rw [supportMod_active,supportMod_localize]
  exact ⟨fun ⟨s,h⟩ => ⟨s.val,s.property,h⟩,fun ⟨s,hs,h⟩ => ⟨⟨s,hs⟩,h⟩⟩

theorem ADMod.pullbackSupportOn_lt_of_calibre (ha : ADMod J A) (unc : ℵ₀ < κ)
    (cal : ModFinCalibre K κ) (hg : KatetovMap K ((generatedMod J A).localize (· ∈ Z)) g) :
    #(pullbackSupportOn J A K g Z) < κ := by
  rw [pullbackSupportOn_eq]
  apply (ha.localize_active Z).pullbackSupport_lt_of_calibre unc cal
  rwa [generatedMod_active,← generatedMod_localize]

theorem ADMod.localize_map_of_countable_support (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (hz : Positive (generatedMod J A) Z)
    (hg : KatetovMap K ((generatedMod J A).localize (· ∈ Z)) g)
    (count : (pullbackSupportOn J A K g Z).Countable) :
    ∃ W ⊆ Z, Positive (generatedMod J A) W ∧ KatetovMap K (J.localize (· ∈ W)) g := by
  obtain ⟨W,sub,pos,thin,_⟩ := ha.avoid_countable_support_positive hj hp hz
    (fun s : {s : Set Y // K.Small (· ∈ s)} => g ⁻¹' s.val) (fun s => hg _ s.property) count
  refine ⟨W,sub,pos,fun s hs => ?_⟩
  change J.Small (· ∈ ((g ⁻¹' s) ∩ W : Set ℕ))
  rw [inter_comm]
  exact thin ⟨s,hs⟩

/-- Calibre at the first uncountable cardinal needs no definability hypothesis. -/
theorem ADMod.localize_calibre_map (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (hz : Positive (generatedMod J A) Z)
    (cal : ModFinCalibre K ℵ₁) (hg : KatetovMap K ((generatedMod J A).localize (· ∈ Z)) g) :
    ∃ W ⊆ Z, Positive (generatedMod J A) W ∧ KatetovMap K (J.localize (· ∈ W)) g :=
  ha.localize_map_of_countable_support hj hp hz hg
    (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp
      (ha.pullbackSupportOn_lt_of_calibre aleph0_lt_aleph_one cal hg)))

section Analytic
variable {I : SetIdeal ℕ} {f : ℕ → ℕ}

theorem ADMod.analytic_calibre_support_countable (ha : ADMod J A) (hf : FSigma J)
    (an : AnalyticSet I.codes) (cal : ModFinCalibre I compactPartitionNumber)
    (hm : KatetovMap I ((generatedMod J A).localize (· ∈ Z)) f) :
    (pullbackSupportOn J A I f Z).Countable := by
  have unc := aleph0_lt_boundingNumber.trans_le
    (bounding_le_dominating.trans dominatingNumber_le_compactPartitionNumber)
  have size := ha.pullbackSupportOn_lt_of_calibre unc cal hm
  rw [pullbackSupportOn_eq] at size ⊢
  by_contra many
  apply size.not_ge
  refine (ha.localize_active Z).compactPartitionNumber_le_pullbackSupport
    (hf.localize Z) an ?_ many
  rwa [generatedMod_active,← generatedMod_localize]

/-- For analytic sources the compact partition threshold suffices, with
no restriction on the number of generators or on their active traces. -/
theorem ADMod.localize_analytic_calibre_map (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) (hz : Positive (generatedMod J A) Z)
    (an : AnalyticSet I.codes) (cal : ModFinCalibre I compactPartitionNumber)
    (hm : KatetovMap I ((generatedMod J A).localize (· ∈ Z)) f) :
    ∃ W ⊆ Z, Positive (generatedMod J A) W ∧ KatetovMap I (J.localize (· ∈ W)) f :=
  ha.localize_map_of_countable_support hj hf.positivePseudointersections hz hm
    (ha.analytic_calibre_support_countable hf an cal hm)

end Analytic
end MADTheory
end InfinitaryCombinatorics
