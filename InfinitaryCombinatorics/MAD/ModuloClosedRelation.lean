import InfinitaryCombinatorics.MAD.SupportHeredity
import InfinitaryCombinatorics.MAD.SupportRefinement

/-!
# Simultaneous avoidance for closed relations

A parameter may have any number of outputs. Pass to the whole closed
relation as parameter space, retaining the property that every nonempty
countable closed set has an isolated point. No selection of outputs or
Polishness of the parameter space is required.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants TopologicalSpace

variable {P : Type} [TopologicalSpace P] [MetrizableSpace P] [SecondCountableTopology P]
  {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ}

theorem ADMod.countable_support_of_lt_dominating (ha : ADMod J A)
    (hf : FSigma J) (hp : ScatteredCountableClosed P)
    {c : P → ℕ → Bool} (hc : Continuous c)
    (hs : ∀ p, (generatedMod J A).Small (fun n => c p n = true))
    (small : #(⋃ p, supportMod J A {n | c p n = true}) < dominatingNumber) :
    (⋃ p, supportMod J A {n | c p n = true}).Countable :=
  countable_support_of_lt_dominatingNumber hp _
    (fun p => ha.supportMod_finite (hs p))
    (fun _ hF => ha.supportMod_countable_bound_isFσ hf hc hs hF.countable) small

/-- The countable subfamily controls the traces on Z of every output. -/
theorem ADMod.countable_relation_support (ha : ADMod J A)
    (hf : FSigma J) (hp : ScatteredCountableClosed P)
    {R : Set (P × (ℕ → Bool))} (hr : IsClosed R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ)))
    (small : #(⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)) < dominatingNumber) :
    (⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)).Countable := by
  have hR := (hp.prod_compact (ℕ → Bool)).closed hr
  have out : Continuous (fun r : R => r.val.2) := continuous_snd.comp continuous_subtypeVal
  obtain ⟨c,hc,eq⟩ := continuous_trace_code out Z
  have sc (r : R) : (generatedMod J A).Small (fun n => c r n = true) := by
    change (generatedMod J A).Small (· ∈ {n | c r n = true})
    rw [eq]
    exact hs _ r.property
  have same : (⋃ r : R, supportMod J A {n | c r n = true}) =
      ⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z) :=
    iUnion_congr fun r => congrArg (supportMod J A) (eq r)
  rw [← same] at small ⊢
  exact ha.countable_support_of_lt_dominating hf hR hc sc small

theorem ADMod.countable_fσ_relation_support (ha : ADMod J A)
    (hf : FSigma J) (hp : ScatteredCountableClosed P)
    {R : Set (P × (ℕ → Bool))} (hr : IsFσSet R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ)))
    (small : #(⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)) < dominatingNumber) :
    (⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)).Countable := by
  obtain ⟨F,closed,eq⟩ := hr
  let S (r : P × (ℕ → Bool)) := supportMod J A ({n | r.2 n = true} ∩ Z)
  have each (i : ℕ) : (⋃ r : F i, S r.val).Countable := by
    have sub : F i ⊆ R := by rw [eq]; exact subset_iUnion F i
    apply ha.countable_relation_support hf hp (closed i) (fun r h => hs r (sub h))
    have less : (⋃ r : F i, S r.val) ⊆ ⋃ r : R, S r.val :=
      iUnion_subset fun r => subset_iUnion (fun z : R => S z.val) ⟨r.val,sub r.property⟩
    exact (mk_le_mk_of_subset less).trans_lt small
  apply (countable_iUnion each).mono
  intro a h
  obtain ⟨⟨r,hr⟩,mem⟩ := mem_iUnion.mp h
  rw [eq] at hr
  obtain ⟨i,m⟩ := mem_iUnion.mp hr
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨r,m⟩,mem⟩⟩

/-- Only the traces of actual outputs need to use fewer than 𝔡 generators. -/
theorem ADMod.avoid_fσ_relation (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (hp : ScatteredCountableClosed P)
    (hz : Positive (generatedMod J A) Z)
    {R : Set (P × (ℕ → Bool))} (hr : IsFσSet R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ)))
    (small : #(⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)) < dominatingNumber) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  have hc := ha.countable_fσ_relation_support hf hp hr hs small
  obtain ⟨Y,y,pos,thin,_⟩ := ha.avoid_countable_support_positive hj hf.positivePseudointersections
    hz (fun r : R => {n | r.val.2 n = true}) (fun r => hs _ r.property) hc
  exact ⟨Y,y,pos,fun p d mem => thin ⟨(p,d),mem⟩⟩

/-- One positive Y avoids all outputs, even if only their traces on Z
are small in the generated ideal. -/
theorem ADMod.avoid_closed_relation (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (hp : ScatteredCountableClosed P)
    (hz : Positive (generatedMod J A) Z) (bound : #(supportMod J A Z) < dominatingNumber)
    {R : Set (P × (ℕ → Bool))} (hr : IsClosed R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  have sub : (⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)) ⊆ supportMod J A Z :=
    iUnion_subset fun _ => supportMod_mono inter_subset_right
  apply ha.avoid_fσ_relation hj hf hp hz _ hs ((mk_le_mk_of_subset sub).trans_lt bound)
  exact ⟨fun _ => R,fun _ => hr,(iUnion_const (ι := ℕ) R).symm⟩

theorem ADMod.dominating_le_support_of_fσ_hits (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (hp : ScatteredCountableClosed P)
    (hz : Positive (generatedMod J A) Z)
    {R : Set (P × (ℕ → Bool))} (hr : IsFσSet R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ)))
    (hit : ∀ Y ⊆ Z, Positive (generatedMod J A) Y →
      ∃ p d, (p,d) ∈ R ∧ Positive J (Y ∩ {n | d n = true})) :
    dominatingNumber ≤ #(⋃ r : R, supportMod J A ({n | r.val.2 n = true} ∩ Z)) := by
  by_contra! small
  obtain ⟨Y,y,pos,thin⟩ := ha.avoid_fσ_relation hj hf hp hz hr hs small
  obtain ⟨p,d,mem,h⟩ := hit Y y pos
  exact h (thin p d mem)

open MeasureTheory

theorem ADMod.avoid_analytic_outputs (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (hz : Positive (generatedMod J A) Z)
    (bound : #(supportMod J A Z) < compactPartitionNumber)
    {D : Set (ℕ → Bool)} (hd : AnalyticSet D)
    (hs : ∀ d ∈ D, (generatedMod J A).Small (· ∈ ({n | d n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ d ∈ D, J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) := by
  obtain ⟨Q,_,_,d,c,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hd
  obtain ⟨Y,y,pos,thin,_⟩ := ha.avoid_polish_positive hj hf hz bound c
    (fun p => hs (d p) (mem_range_self p))
  exact ⟨Y,y,pos,by rintro _ ⟨p,rfl⟩; exact thin p⟩

end InfinitaryCombinatorics.MADTheory
