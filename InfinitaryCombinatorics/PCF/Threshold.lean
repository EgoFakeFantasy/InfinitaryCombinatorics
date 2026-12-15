import InfinitaryCombinatorics.PCF.Bounds

/-! The PCF filtration is defined by cofinal families, without presuming that
every product comes equipped with a scale. All its ideals are on I. -/
namespace InfinitaryCombinatorics.PCF
open PcfProject Cardinal Set
universe u
variable {I : Type u} (a : I → Cardinal.{u})

def CofBelow (J : Ideal I) (κ : Cardinal.{u}) : Prop :=
  ∃ D : Set (Section a), #D < κ ∧ (frame a J).IsCofinalFamily (fun d : D => d.val)

theorem cofBelow_iff {J : Ideal I} {μ : Cardinal.{u}}
    (ht : HasTrueCofinality (frame a J) (length μ)) (κ : Cardinal.{u}) :
    CofBelow a J κ ↔ μ < κ := by
  constructor
  · rintro ⟨D, hd, hc⟩
    have h := ht.cardinal_le_of_cofinalFamily (fun d : D => d.val) hc
    have hle : μ ≤ #D := by simpa only [length, Point, mk_ord_toType] using h
    exact hle.trans_lt hd
  · intro h
    obtain ⟨s⟩ := ht.hasScaleWitness
    let d : Point μ → Section a := s.seq
    have he : #(Point μ) = μ := mk_ord_toType μ
    refine ⟨range d, lt_of_le_of_lt mk_range_le (he.trans_lt h), fun g => ?_⟩
    obtain ⟨i,hi⟩ := s.cofinal g
    exact ⟨⟨d i,mem_range_self _⟩,hi⟩

/-- J below κ: every ultrafilter concentrating on the set has reduced-product
cofinality strictly below κ. -/
def belowIdeal (κ : Cardinal.{u}) : Ideal I where
  Small s := ∀ J : Ideal I, J.IsUltrafilterDual → ¬ J.Small (· ∈ s) → CofBelow a J κ
  empty_small := fun J _ hn => (hn J.empty_small).elim
  subset_small h hsub J hu hn := h J hu (fun hs => hn (J.subset_small hs hsub))
  union_small := by
    intro s t hs ht J hu hn
    by_cases h : J.Small s
    · exact ht J hu (fun hh => hn (J.union_small h hh))
    · exact hs J hu h

theorem below_mono {κ μ : Cardinal.{u}} (h : κ ≤ μ) :
    Ideal.Le (belowIdeal a κ) (belowIdeal a μ) := by
  intro s hs J hu hn
  obtain ⟨D, hd, hc⟩ := hs J hu hn
  exact ⟨D, hd.trans_le h, hc⟩

theorem positive_threshold {κ μ : Cardinal.{u}} {J : Ideal I}
    (hu : J.IsUltrafilterDual) (ht : HasTrueCofinality (frame a J) (length μ))
    (h : κ ≤ μ) : Ideal.Le (belowIdeal a κ) J := by
  intro s hs
  exact Classical.byContradiction (fun hn => h.not_gt ((cofBelow_iff a ht κ).mp (hs J hu hn)))

theorem threshold_proper {κ μ : Cardinal.{u}} (hμ : Possible a μ) (h : κ ≤ μ) :
    (belowIdeal a κ).IsProper := by
  obtain ⟨_, J, hu, ht⟩ := hμ
  exact fun hs => hu.1 (positive_threshold a hu ht h _ hs)

theorem finite_threshold [Finite I] (ha : ∀ i, (a i).IsRegular)
    (κ : Cardinal.{u}) (s : Set I) :
    (belowIdeal a κ).Small (· ∈ s) ↔ ∀ i ∈ s, a i < κ := by
  classical
  constructor
  · intro hs i hi
    apply (cofBelow_iff a (principal_tcf a ha i) κ).mp
    exact hs _ (Ideal.excludePoint_isUltrafilterDual i) (fun hn => hn hi)
  · intro h J hu hn
    letI := Fintype.ofFinite I
    obtain ⟨i, _, hi⟩ := hu.exists_eventually_of_finset_cover
      (P := fun i j => j = i) Finset.univ
      (J.eventually_of_forall (fun j => ⟨j, Finset.mem_univ _, rfl⟩))
    have hj : J = Ideal.excludePoint i :=
      (hu.pushforward_eq_excludePoint_iff_eventually_eq id i).mpr hi
    subst J
    exact (cofBelow_iff a (principal_tcf a ha i) κ).mpr (h i (Classical.byContradiction hn))

/-- A generator modulo J below κ describes the entire next ideal. -/
def Generates (κ : Cardinal.{u}) (b : Set I) : Prop :=
  ∀ s : Set I, (belowIdeal a (Order.succ κ)).Small (· ∈ s) ↔ (belowIdeal a κ).Small (· ∈ s \ b)

theorem finite_generator [Finite I] (ha : ∀ i, (a i).IsRegular) (κ : Cardinal.{u}) :
    Generates a κ {i | a i = κ} := by
  intro s
  rw [finite_threshold a ha, finite_threshold a ha]
  constructor
  · intro h i hi
    exact lt_of_le_of_ne (Order.lt_succ_iff.mp (h i hi.1)) hi.2
  · intro h i hi
    apply Order.lt_succ_iff.mpr
    by_cases he : a i = κ
    · exact he.le
    · exact (h i ⟨hi, he⟩).le

end InfinitaryCombinatorics.PCF
