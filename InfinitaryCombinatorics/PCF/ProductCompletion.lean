import InfinitaryCombinatorics.PCF.GeneratorCompactness
import InfinitaryCombinatorics.PCF.StrictRevisedPowers

/-!
# Product cofinality and the completion of the threshold ideal

Abraham–Magidor, Cardinal Arithmetic, Theorems 8.5–8.6 and Corollary 8.7.
The pointwise strict cofinality using < σ rows is the supremum of
the actual σ-complete spectrum. The supremum need not be a maximum.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {S : Set I}
  {L M σ θ τ : Cardinal.{u}} {D : Set (Section a)}

/-- Every target lies pointwise strictly below the supremum of < σ
rows. A different selected row may do the work at each coordinate. -/
def JointlyCofinal (a : I → Cardinal.{u}) (σ : Cardinal.{u}) (D : Set (Section a)) : Prop :=
  ∀ g : Section a, ∃ F : Set D, #F < σ ∧ ∀ i, ∃ d ∈ F, g i < d.val i

noncomputable def jointCofinality (a : I → Cardinal.{u}) (σ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {M | ∃ D : Set (Section a), #D ≤ M ∧ JointlyCofinal a σ D}

theorem jointlyCofinal_iff (hr : ∀ i, (a i).IsRegular) :
    JointlyCofinal a σ D ↔ GammaCofinal a #I σ D := by
  constructor
  · intro h g S _
    obtain ⟨F,hF,h⟩ := h g
    refine ⟨F,hF,fun i _ => ?_⟩
    obtain ⟨d,hd,hx⟩ := h i
    exact ⟨d,hd,hx.le⟩
  intro h g
  obtain ⟨b,hb⟩ := section_bound hr (ι := Point 1)
    (fun i => (mk_ord_toType _).trans_lt (one_lt_aleph0.trans_le (hr i).aleph0_le))
    (fun _ => g)
  obtain ⟨F,hF,h⟩ := h b univ mk_univ.le
  refine ⟨F,hF,fun i => ?_⟩
  obtain ⟨d,hd,hx⟩ := h i (mem_univ _)
  exact ⟨d,hd,(hb (Ordinal.ToType.mk ⟨0,by simp⟩) i).trans_le hx⟩

theorem jointCofinality_spec (hr : ∀ i, (a i).IsRegular) (hs : 1 < σ) :
    IsLeast {M | ∃ D : Set (Section a), #D ≤ M ∧ JointlyCofinal a σ D}
      (jointCofinality a σ) := by
  let P := {M | ∃ D : Set (Section a), #D ≤ M ∧ JointlyCofinal a σ D}
  have h : #(Section a) ∈ P := by
    refine ⟨univ,mk_univ.le,(jointlyCofinal_iff hr).mpr (fun g _ _ => ?_)⟩
    let x : (univ : Set (Section a)) := ⟨g,mem_univ _⟩
    exact ⟨{x},(mk_singleton x).trans_lt hs, fun _ _ => ⟨x,mem_singleton _,le_rfl⟩⟩
  obtain ⟨M,hM,hmin⟩ := Cardinal.lt_wf.has_min P ⟨_,h⟩
  have he : IsLeast P M := ⟨hM,fun _ h => le_of_not_gt (hmin _ h)⟩
  exact (show jointCofinality a σ = M from he.csInf_eq).symm ▸ he

/-- A nonempty product requires at least ℵ₀ rows, however many
of those rows are allowed per target. -/
theorem JointlyCofinal.infinite [Nonempty I] (h : JointlyCofinal a σ D)
    (hr : ∀ i, (a i).IsRegular) : ℵ₀ ≤ #D := by
  by_contra! hl
  obtain ⟨b,hb⟩ := section_bound hr (fun i => hl.trans_le (hr i).aleph0_le)
    (fun d : D => d.val)
  obtain ⟨_,_,hf⟩ := h b
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨d,_,hd⟩ := hf i
  exact hd.not_ge (hb d i).le

theorem jointCofinality_le_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) :
    jointCofinality a σ ≤ M ↔ ∀ τ, CompletePossible a σ τ → τ ≤ M := by
  have spec := jointCofinality_spec hr (one_lt_aleph0.trans_le hs.aleph0_le)
  cases isEmpty_or_nonempty I with
  | inl h =>
    constructor
    · rintro _ τ ⟨_,J,hj,_⟩
      exact (hj (J.subset_small J.empty_small fun i _ => isEmptyElim i)).elim
    intro _
    exact spec.2 ⟨∅,by simp,fun _ => ⟨∅,by simpa using hs.pos,fun i => isEmptyElim i⟩⟩
  | inr h =>
    constructor
    · intro hM
      obtain ⟨D,hD,hd⟩ := spec.1
      have e := (gamma_cofinal_iff hr hp hs ((hd.infinite hr).trans (hD.trans hM)) #I).mp
        ⟨D,hD.trans hM,(jointlyCofinal_iff hr).mp hd⟩
      rintro τ ⟨hτ,J,hj,hc,ht⟩
      exact e J univ τ hj hc mk_univ.le (J.eventually_of_forall fun _ => trivial) hτ ht
    intro H
    obtain ⟨i⟩ := h
    have hm := (hr i).aleph0_le.trans
      (H _ (CompleteOn.coordinate hr (mem_univ i)).completePossible)
    obtain ⟨D,hD,hd⟩ := (gamma_cofinal_iff hr hp hs hm #I).mpr
      (fun J _ τ hj hc _ _ hτ ht => H τ ⟨hτ,J,hj,hc,ht⟩)
    exact spec.2 ⟨D,hD,(jointlyCofinal_iff hr).mpr hd⟩

theorem jointCofinality_eq (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) :
    jointCofinality a σ = sSup {τ | CompletePossible a σ τ} := by
  have h := (jointCofinality_le_iff hr hp hs).mp le_rfl
  exact le_antisymm ((jointCofinality_le_iff hr hp hs).mpr (fun _ ht =>
    le_csSup ⟨_,fun _ hx => h _ hx⟩ ht)) (csSup_le' fun _ ht => h _ ht)

theorem jointCofinality_restrict_le_iff (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    jointCofinality (fun i : S => a i.val) σ ≤ M ↔ ∀ τ, CompleteOn a S σ τ → τ ≤ M := by
  rw [jointCofinality_le_iff (fun i => hr i.val) (fun i => (mk_set_le S).trans_lt (hp _)) hs]
  simp only [completePossible_restrict_iff hr]

/-- In particular no maximum or attainment assumption is needed. -/
theorem jointCofinality_iUnion {Y : Type u} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) (hy : #Y < σ) (T : Y → Set I) :
    jointCofinality (fun i : (⋃ y, T y) => a i.val) σ =
      ⨆ y, jointCofinality (fun i : T y => a i.val) σ := by
  have hb := Cardinal.bddAbove_of_small
    (s := range (fun y => jointCofinality (fun i : T y => a i.val) σ))
  have e := (jointCofinality_restrict_le_iff (S := ⋃ y, T y) hr hp hs).mp le_rfl
  refine le_antisymm ((jointCofinality_restrict_le_iff hr hp hs).mpr ?_) (ciSup_le' ?_)
  · intro τ ht
    obtain ⟨y,hy'⟩ := (completeOn_iUnion_iff hr hy T).mp ht
    exact ((jointCofinality_restrict_le_iff hr hp hs).mp le_rfl τ hy').trans (le_ciSup hb y)
  intro y
  exact (jointCofinality_restrict_le_iff hr hp hs).mpr
    (fun τ ht => e τ (ht.mono (subset_iUnion _ y)))

/-- The threshold ideal completed under unions of < σ members tests
exactly the true cofinalities from σ-complete ideals. -/
theorem completion_small_iff_spectrum (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    (completion (belowIdeal a L) hs).Small (· ∈ S) ↔ ∀ τ, CompleteOn a S σ τ → τ < L := by
  constructor
  · rintro h τ ⟨ht,J,hj,hc,he,hτ⟩
    exact lt_of_not_ge fun hl => (below_completion_iff hr hp hs S).mpr
      ⟨J,τ,hj,hc,he,hl,ht,strict_scale_of_tcf hr hτ ht⟩ h
  intro h
  by_contra hn
  obtain ⟨J,τ,hj,hc,he,hl,ht,⟨s⟩⟩ := (below_completion_iff hr hp hs S).mp hn
  exact (h τ ⟨ht,J,hj,hc,he,tcf_of_scale _ ht (s.toScale hj)⟩).not_ge hl

/-- Abraham–Magidor 8.6. For an empty support the left side is
automatic; the product convention gives joint cofinality zero. -/
theorem completion_small_iff_joint_lt (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) (hl : σ ≤ L.ord.cof) :
    (completion (belowIdeal a L) hs).Small (· ∈ S) ↔
      jointCofinality (fun i : S => a i.val) σ < L := by
  rw [completion_small_iff_spectrum hr hp hs]
  constructor
  · intro h
    obtain ⟨ρ,hρ,h⟩ := completeOn_bounded hr hp hs hl h
    exact ((jointCofinality_restrict_le_iff hr hp hs).mpr h).trans_lt hρ
  exact fun h τ ht => ((jointCofinality_restrict_le_iff hr hp hs).mp le_rfl τ ht).trans_lt h

/-- Abraham–Magidor 8.7. No cofinality side condition on L. -/
theorem completion_small_iff_joint_le (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    (completion (belowIdeal a (Order.succ L)) hs).Small (· ∈ S) ↔
      jointCofinality (fun i : S => a i.val) σ ≤ L := by
  rw [completion_small_iff_spectrum hr hp hs,jointCofinality_restrict_le_iff hr hp hs]
  simp only [Order.lt_succ_iff]

/-- Numerical product tests can be used directly in the exact
revised power criteria. -/
theorem smallProductTest_iff_joint (hs : σ.IsRegular) :
    SmallProductTest L θ σ M ↔
    ∀ (I : Type u) (a : I → Cardinal.{u}), #I < θ → Function.Injective a →
      (∀ i, (a i).IsRegular) → (∀ i, θ ≤ a i) → (∀ i, a i < L) →
      jointCofinality a σ ≤ M := by
  exact ⟨fun h I a hi ha hr hl hu =>
    (jointCofinality_le_iff hr (fun i => hi.trans_le (hl i)) hs).mpr (h I a hi ha hr hl hu),
    fun h I a hi ha hr hl hu =>
    (jointCofinality_le_iff hr (fun i => hi.trans_le (hl i)) hs).mp (h I a hi ha hr hl hu)⟩

end InfinitaryCombinatorics.PCF
