import InfinitaryCombinatorics.PCF.NormalPseudopowers

/-!
# Lower bounds for diagonal covering

Eisworth, *Covering numbers and pcf theory*, Definition 4.9 and
Theorem 2 (2) ≤ (4) ≤ (1). Covering families consist of sets of
exactly κ elements. No progressivity condition is imposed on the
product of all regulars in (κ,λ].
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {κ M τ L : Cardinal.{u}}

def DiagonalCoverBound (X : Type u) (κ M : Cardinal.{u}) : Prop :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C = κ) ∧
    ∀ g : Point κ → X, DiagonalCover univ (fun C : P => {i | g i ∈ C.val})

noncomputable def diagonalCov (X : Type u) (κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {M | DiagonalCoverBound X κ M}

/-- A convenient criterion with sets of size *at most* κ and one
positive block per list and proper normal ideal. Pad all blocks with
the same fixed set and recover the original strict diagonal indices. -/
theorem diagonalCoverBound_iff (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ ≤ #X) :
    DiagonalCoverBound X κ M ↔ ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C ≤ κ) ∧
      ∀ (g : Point κ → X) (J : Ideal (Point κ)), J.IsProper → IsNormalIdeal J →
        ∃ C ∈ P, ¬ J.Small (· ∈ (g ⁻¹' C)) := by
  constructor
  · rintro ⟨P,hp,hc,hg⟩
    refine ⟨P,hp,fun _ h => (hc _ h).le,?_⟩
    intro g J hj hn
    obtain ⟨C,hC⟩ := (diagonalCover_iff_normal hk hu).mp (hg g) J hj hn
    exact ⟨_,C.property,hC⟩
  rintro ⟨P,hp,hc,hg⟩
  obtain ⟨e⟩ : Nonempty (Point κ ↪ X) := (mk_ord_toType _).trans_le hx
  have he : #(range e) = κ := by
    simpa only [lift_id,Point,mk_ord_toType] using mk_range_eq_of_injective e.injective
  let f (C : Set X) := C ∪ range e
  refine ⟨f '' P,mk_image_le.trans hp,?_,fun g => (diagonalCover_iff_normal hk hu).mpr ?_⟩
  · rintro _ ⟨C,hC,rfl⟩
    exact le_antisymm ((mk_union_le _ _).trans
      ((add_le_add (hc C hC) he.le).trans_eq (add_eq_self hk.aleph0_le)))
      (he.symm.trans_le (mk_le_mk_of_subset subset_union_right))
  intro J hj hn
  obtain ⟨C,hC,h⟩ := hg g J hj hn
  exact ⟨⟨_,mem_image_of_mem f hC⟩,fun H => h (J.subset_small H fun _ h' => Or.inl h')⟩

theorem diagonalCov_spec (X : Type u) (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ ≤ #X) :
    IsLeast {M | DiagonalCoverBound X κ M} (diagonalCov X κ) := by
  let P := {C : Set X | #C ≤ κ}
  have h : DiagonalCoverBound X κ #P := by
    refine (diagonalCoverBound_iff hk hu hx).mpr ⟨P,le_rfl,fun _ h => h,?_⟩
    intro g J hj _
    exact ⟨range g,mk_range_le.trans_eq (mk_ord_toType _),
      fun h => hj (J.subset_small h fun i _ => mem_range_self i)⟩
  obtain ⟨M,hM,hm⟩ := Cardinal.lt_wf.has_min {M | DiagonalCoverBound X κ M} ⟨_,h⟩
  have he : IsLeast {M | DiagonalCoverBound X κ M} M :=
    ⟨hM,fun _ h' => le_of_not_gt (hm _ h')⟩
  exact (show diagonalCov X κ = M from he.csInf_eq).symm ▸ he

/-- All test maps are served by the same family of sections. -/
theorem DiagonalCoverBound.cofinal (h : DiagonalCoverBound X κ M)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X) :
    ∃ D : Set (Section a), #D ≤ M ∧ NormalCofinalOn a (univ : Set (Point κ → I)) D := by
  classical
  obtain ⟨P,hp,hc,hcov⟩ := h
  have emb (i) : Nonempty (Point (a i) ↪ X) := (mk_ord_toType _).trans_le (hb i)
  let e (i) := Classical.choice (emb i)
  have bound (C : P) (i) : ∃ x : Point (a i), ∀ y, e i y ∈ C.val → y < x := by
    obtain ⟨x,hx⟩ := strict_bound (hr i)
      ((mk_preimage_of_injective (e i) _ (e i).injective).trans_lt
        ((hc C.val C.property).trans_lt (ha i))) Subtype.val
    exact ⟨x,fun y hy => hx ⟨y,hy⟩⟩
  choose d hd using bound
  refine ⟨range d,mk_range_le.trans hp,?_⟩
  intro p _ g
  obtain ⟨q,hq⟩ := hcov (fun i => e (p i) (g i))
  refine ⟨fun i => ⟨_,mem_range_self (q i)⟩,nonstationary_mono ?_ hq⟩
  intro z hz
  refine ⟨hz.1,?_⟩
  rintro ⟨i,hi,h⟩
  exact hz.2 ⟨i,hi,hd _ _ _ h⟩

theorem DiagonalCoverBound.product_le (h : DiagonalCoverBound X κ M)
    (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X) :
    normalCofinalityOn a (univ : Set (Point κ → I)) ≤ M :=
  (normalCofinalityOn_spec hk hu hr ha _).2 (h.cofinal hr ha hb)

/-- Repetitions in a presentation of the full interval are harmless. -/
theorem normalSpectrum_product_le (h : τ ∈ NormalSpectrum κ L)
    (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ L → ρ ∈ range a) :
    τ ≤ normalCofinalityOn a (univ : Set (Point κ → I)) := by
  obtain ⟨b,hr',hp,hl,ht⟩ := mem_normalSpectrum_iff.mp h
  choose p he using fun i => hall _ (hr' i) (hp i) (hl i)
  have ht' : NormalPossible (a ∘ p) τ := (show a ∘ p = b from funext he).symm ▸ ht
  obtain ⟨D,hD,hd⟩ := (normalCofinalityOn_spec hk hu hr ha
    (univ : Set (Point κ → I))).1
  exact ((hd p (mem_univ _)).lower hk hu ht').trans hD

end InfinitaryCombinatorics.PCF
