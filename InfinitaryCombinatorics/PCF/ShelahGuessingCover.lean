import InfinitaryCombinatorics.PCF.FixedPointCovering
import InfinitaryCombinatorics.Principles.ShelahGuessing.Initial

/-!
# Countable covers and small meeting families

The library's Strong Hypothesis concerns pseudopowers at *all* singular
cardinals. Restricting the inclusion-cofinality formula to countable sets
immediately recovers the pseudopower equation at countable cofinality.
The reverse implication below lists the remaining cofinalities separately.

For the meeting conclusion, covers of proper initial segments suffice.
Their sizes may reach the successor of the size of the segment, even when
the ambient cardinal has countable cofinality.
-/

namespace InfinitaryCombinatorics.PCF

open Cardinal Set
universe u
variable {ρ : Cardinal.{u}}

/-- Cofinality of the inclusion order on countably infinite subsets. -/
noncomputable def countableCof (ρ : Cardinal.{u}) : Cardinal.{u} :=
  Order.cof (FixedSets (Point ρ) ℵ₀)

/-- Countable instance of the covering formula, including the jump at cf = ω. -/
def CountableCoverFormula : Prop :=
  ∀ ρ : Cardinal.{u}, ℵ₀ < ρ →
    countableCof ρ = if ρ.ord.cof = ℵ₀ then Order.succ ρ else ρ

theorem ShelahStrong.countable_formula (h : ShelahStrong.{u}) :
    CountableCoverFormula.{u} := by
  intro ρ hr
  have e := h.ssh_inclusion_cof (Y := Point ρ) le_rfl
    (hr.trans_eq (mk_ord_toType ρ).symm)
  rw [mk_ord_toType] at e
  have hcf := (isRegular_cof (isSuccLimit_ord hr.le)).aleph0_le
  have he : ρ.ord.cof ≤ ℵ₀ ↔ ρ.ord.cof = ℵ₀ :=
    ⟨fun hl => le_antisymm hl hcf, fun he => he.le⟩
  simpa only [countableCof, he] using e

/-- Converse available from the countable formula at a singular of
countable cofinality. -/
theorem CountableCoverFormula.pp_countable (h : CountableCoverFormula.{u})
    (hs : ρ.IsSingular) (hc : ρ.ord.cof = ℵ₀) : pseudopower ρ = Order.succ ρ := by
  have hr := hs.cof_ord_lt
  have ht := hc.symm.trans_lt hr
  have e := h ρ ht
  rw [ite_eq_left hc] at e
  refine le_antisymm ?_ (ppAt_bounds hs le_rfl).1
  unfold pseudopower
  rw [hc]
  exact (ppAt_le_fixedSets_cof le_rfl hs ht (mk_ord_toType ρ).ge).trans_eq e

theorem shelahStrong_iff_countable_and_uncountable :
    ShelahStrong.{u} ↔ CountableCoverFormula.{u} ∧
      ∀ ρ : Cardinal.{u}, ρ.IsSingular → ℵ₀ < ρ.ord.cof →
        pseudopower ρ = Order.succ ρ := by
  refine ⟨fun h => ⟨h.countable_formula,fun ρ hs _ => h ρ hs⟩, ?_⟩
  rintro ⟨h,hu⟩ ρ hs
  rcases (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le.eq_or_lt with he | hl
  · exact h.pp_countable hs he.symm
  · exact hu _ hs hl

/-- The target set need not itself be an initial ordinal. The family
consists of subsets of the target, of size exactly ℵ₀. -/
theorem CountableCoverFormula.cover_subset (h : CountableCoverFormula.{u})
    {X : Type u} (s : Set X) :
    ∃ F : Set (Set X), #F ≤ Order.succ #s ∧
      (∀ t ∈ F, t ⊆ s ∧ #t = ℵ₀) ∧
      ∀ A ⊆ s, #A = ℵ₀ → ∃ t ∈ F, A ⊆ t := by
  rcases lt_trichotomy #s ℵ₀ with hl | he | hg
  · refine ⟨∅,by simp,by simp,fun A ha hm => ?_⟩
    exact (hl.not_ge (hm.ge.trans (mk_le_mk_of_subset ha))).elim
  · refine ⟨{s},?_,?_,fun A ha _ => ⟨s,mem_singleton _,ha⟩⟩
    · rw [mk_singleton,he]
      exact one_lt_aleph0.le.trans (Order.le_succ _)
    · simpa only [mem_singleton_iff,forall_eq,subset_refl,true_and] using he
  obtain ⟨F,hF,hsize⟩ := Order.exists_cof_eq (FixedSets (Point #s) ℵ₀)
  have hb : #F ≤ Order.succ #s := by
    change #F = countableCof #s at hsize
    rw [hsize,h _ hg]
    split
    · exact le_rfl
    · exact Order.le_succ _
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #s)
  let f : Point #s → X := fun x => (e x).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨(fun t => f '' t.val) '' F,mk_image_le.trans hb,?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨image_subset_iff.mpr (fun x _ => (e x).property),
      (mk_image_eq hf).trans t.property⟩
  intro A ha hm
  have hr : A ⊆ range f := by
    intro x hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,ha hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  have hk := (mk_preimage_of_injective_of_subset_range f A hf hr).trans hm
  obtain ⟨t,ht,hsub⟩ := hF ⟨f ⁻¹' A,hk⟩
  refine ⟨_,mem_image_of_mem _ ht,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hr hx
  exact ⟨y,hsub hx,rfl⟩

/-- Taking every proper initial segment avoids any assumption on cf ρ.
The first ω members of an uncountable test set lie in one such segment. -/
theorem CountableCoverFormula.meeting (h : CountableCoverFormula.{u})
    (hr : ℵ₁ ≤ ρ) : ShelahGuessing.H ℵ₁ ρ := by
  choose F hf ht hd using fun x : Point ρ => h.cover_subset (Iio x)
  refine ⟨⋃ x, F x,union_size (aleph0_lt_aleph_one.le.trans hr) (mk_ord_toType _).le
    (fun x => (hf x).trans (Order.succ_le_iff.mpr (ShelahGuessing.size_below x))),
    ?_,fun A ha => ?_⟩
  · intro t hmem
    obtain ⟨x,hx⟩ := mem_iUnion.mp hmem
    exact (ht x _ hx).2
  obtain ⟨x,_,he⟩ := ShelahGuessing.first_segment (aleph0_lt_aleph_one.trans_eq ha.symm)
  obtain ⟨t,hmem,hsub⟩ := hd x _ inter_subset_right he
  exact ⟨t,mem_iUnion.mpr ⟨x,hmem⟩,le_antisymm
    ((mk_le_mk_of_subset inter_subset_left).trans_eq (ht x _ hmem).2)
    (he.ge.trans (mk_le_mk_of_subset (subset_inter hsub inter_subset_left)))⟩

theorem ShelahStrong.meeting (h : ShelahStrong.{u}) (hr : ℵ₁ ≤ ρ) :
    ShelahGuessing.H ℵ₁ ρ :=
  h.countable_formula.meeting hr

end InfinitaryCombinatorics.PCF
