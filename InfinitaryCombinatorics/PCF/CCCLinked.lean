import InfinitaryCombinatorics.PCF.BooleanLayers
import InfinitaryCombinatorics.Forcing.Completion

/-!
# Revised GCH and linked decompositions of ccc orders

Shelah, Sh:575, Theorem 8.1(1); Abraham–Magidor, Theorem 8.23. We first colour arbitrary small subsets
of a complete Boolean algebra. This removes the need for a cardinality
bound on the completion when transferring the result to a preorder.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Forcing
open scoped Ordinal
universe u
variable {B P : Type u} {τ μ L : Cardinal.{u}}

/-- A cofinality-length decomposition with no regularity or continuity
assumption on the set's cardinal. -/
theorem small_cover_cof {S : Set B} (hs : #S = L) (hl : ℵ₀ ≤ L) :
    ∃ F : Point L.ord.cof → Set B, (∀ i, #(F i) < L) ∧ S ⊆ ⋃ i, F i := by
  letI := Cardinal.noMaxOrder hl
  obtain ⟨q,_,hq⟩ := fundamental (Ordinal.cof_toType L.ord).symm
  obtain ⟨e⟩ := Cardinal.eq.mp (hs.trans (mk_ord_toType L).symm)
  let F := fun i => Subtype.val '' (e ⁻¹' Iio (q i))
  refine ⟨F,fun i => (mk_image_le).trans_lt ?_,fun x hx => ?_⟩
  · exact (mk_image_eq e.injective (s := e ⁻¹' Iio (q i))).symm.trans_lt
      ((mk_le_mk_of_subset (image_preimage_subset _ _)).trans_lt (initial_small (q i)))
  · obtain ⟨y,hy⟩ := exists_gt (e ⟨x,hx⟩)
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hq y
    exact mem_iUnion.mpr ⟨i,⟨⟨x,hx⟩,hy.trans_le hi,rfl⟩⟩

/-- Revised GCH at any uncountable strong limit τ suffices.
The ambient complete algebra may have size larger than 2^μ. -/
theorem linked_with_chain [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}
    (hcc : ChainCondition κ B) (hk : κ < τ)
    (ht : τ.IsStrongLimit) (hu : ℵ₀ < τ) (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ)
    {S : Set B} (hs : #S ≤ 2 ^ μ) : LinkedOn S μ := by
  have hτ : τ ≤ μ := by
    by_contra! h
    exact (cantor μ).not_ge ((power_le_power_right ((show 2 ≤ ℵ₀ by simp).trans hm)).trans
      ((le_powerlt μ h).trans_eq hp))
  suffices ∀ L : Cardinal.{u}, ∀ Y : Set B, #Y = L → L ≤ 2 ^ μ → LinkedOn Y μ from
    this _ S rfl hs
  intro L
  induction L using Cardinal.lt_wf.induction with
  | ind L ih =>
    intro Y hY hl
    rcases le_or_gt L μ with hle | hgt
    · exact linked_small hm (hY.trans_le hle)
    have ha := hm.trans hgt.le
    have smaller : ∀ X : Set B, #X < L → LinkedOn X μ :=
      fun X hX => ih _ hX X rfl (hX.le.trans hl)
    obtain ⟨F,hF,hcov⟩ := small_cover_cof hY ha
    rcases le_or_gt L.ord.cof μ with hc | hc
    · exact (LinkedOn.iUnion hm ((mk_ord_toType _).trans_le hc)
        (fun i => smaller (F i) (hF i))).mono hcov
    obtain ⟨σ,hts,hks,hs,_,hd⟩ := rich_stages_above (B := B) ht hu (hτ.trans_lt hc) hk
    obtain ⟨G,hG,hg,hinc,hprop⟩ := small_stages ha (fun i => initial_small i) F hF
      (fun _ D => BoolStage D ∧ MeetRich D σ) hd
    have hσ : μ ^ ((2 : Cardinal.{u}) ^ σ) = μ := ((le_powerlt μ (ht.isStrongPrelimit hts)).trans_eq hp).antisymm
      (self_le_power _ (Cardinal.one_le_iff_pos.mpr (power_pos _ (by simp))))
    have hcc' : ChainCondition σ B := fun A hx hy =>
      (hcc A hx hy).trans hks
    have hi := (mk_ord_toType _).trans_le ((Ordinal.cof_ord_le L).trans hl)
    apply (linked_rich_layers hs.le hm hσ (cantor σ).le
      (fun _ h => power_le_power_left (by simp) h.le) hi hcc' hG
      (fun i => (hprop i).1) (fun i => smaller _ (hg i)) (fun i => (hprop i).2)).mono
    exact hcov.trans (iUnion_mono hinc)

theorem linked_of_revised [CompleteBooleanAlgebra B] (hcc : ChainCondition ℵ₁ B)
    (ht : τ.IsStrongLimit) (hu : ℵ₀ < τ) (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ)
    {S : Set B} (hs : #S ≤ 2 ^ μ) : LinkedOn S μ := by
  apply linked_with_chain hcc _ ht hu hm hp hs
  exact (aleph_one_le_iff.mpr (cantor ℵ₀)).trans_lt (ht.isStrongPrelimit hu)

/-- Transfer through the completion by colouring the actual cones in X.
In particular no separativity or cardinal bound on P is needed. -/
theorem ccc_colour [Preorder P] (hcc : CCC P) (ht : τ.IsStrongLimit)
    (hu : ℵ₀ < τ) (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ)
    {X : Set P} (hx : #X ≤ 2 ^ μ) :
    ∃ c : P → Point μ, ∀ x ∈ X, ∀ y ∈ X, c x = c y → Compatible x y := by
  obtain ⟨c,hc⟩ := linked_of_revised hcc.completion ht hu hm hp
    (S := cone '' X) (mk_image_le.trans hx)
  exact ⟨c ∘ cone,fun x h y k e => cone_compat.mp
    (hc _ (mem_image_of_mem _ h) (cone_pos x) _ (mem_image_of_mem _ k) (cone_pos y) e)⟩

/-- Ccc on a Boolean algebra means disjoint positive families are countable.
The input B is not assumed complete. -/
theorem positive_ccc [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → A.Countable) :
    CCC {x : B // x ≠ ⊥} := by
  intro A ha
  have hc : (Subtype.val '' A).Countable := by
    apply hcc
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      by_contra! hn
      exact ha hx hy (fun e => h (congrArg Subtype.val e))
        ⟨⟨_,hn⟩,inf_le_left,inf_le_right⟩
  exact (hc.preimage Subtype.val_injective).mono (subset_preimage_image _ _)

/-- Abraham–Magidor, Theorem 8.23, for arbitrary ccc Boolean algebras. -/
theorem ccc_linked [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → A.Countable)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< (ℶ_ ω) = μ) (hb : #B ≤ 2 ^ μ) :
    LinkedOn (univ : Set B) μ := by
  have hs := isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit
  have hu := beth_zero.symm.trans_lt (beth_strictMono Ordinal.omega0_pos)
  obtain ⟨c,hc⟩ := ccc_colour (positive_ccc hcc) hs hu hm hp (X := univ)
    (by rw [mk_univ]; exact (mk_subtype_le _).trans hb)
  refine linked_of_colour hm (fun x => c ⟨x.val,x.property.2⟩) (fun x y h => ?_)
  obtain ⟨z,hz,hz'⟩ := hc ⟨x.val,x.property.2⟩ (mem_univ _) ⟨y.val,y.property.2⟩ (mem_univ _) h
  exact fun e => z.property (bot_unique ((le_inf (show z.val ≤ x.val from hz)
    (show z.val ≤ y.val from hz')).trans_eq e))

end InfinitaryCombinatorics.PCF
