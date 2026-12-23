import Formalizations.UniversalNull.BirthQuotient
import Formalizations.UniversalNull.RegularSupport

/-! Orbit saturation on the forest times an arbitrary complete column. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u

variable {Z T : Type u} [TopologicalSpace Z] [Nonempty Z] [CompactSpace Z]
    [CompleteBooleanAlgebra T] (f : CompleteLatticeHom T (Algebra Z T))
    (pr : project f = projection)

include pr in
theorem pair_below (q : Pair Z T) {t : T} (h : cone q ≤ f t) : q.val.2 ≤ t := by
  have le := (project_le f).mpr h
  rw [pr] at le
  exact le_trans (show q.val.2 ≤ projection (cone q) from le_iSup₂_of_le q le_rfl le_rfl) le

include pr in
theorem column_bound (p : Pair Z T) (un : p.val.1 = univ) :
    f p.val.2 ≤ cone p := by
  apply (cone_span _).2
  rintro _ ⟨h,q,rfl⟩
  exact cone_mono ⟨show q.val.1 ⊆ p.val.1 by rw [un]; exact subset_univ _,pair_below f pr q h⟩

theorem orbit_open (u : OpenPart Z) (hu : u.val.Nonempty) :
    ∀ᶠ x in residual (World Z), x ∈ ⋃ g : Move, (pull g u).val := by
  let V := ⋃ g : Move, (pull g u).val
  have op : IsOpen V := isOpen_iUnion fun g => (pull g u).property
  apply fixed_base op.measurableSet
  · intro g
    apply Eventually.of_forall
    intro x
    simp only [V,mem_iUnion,pull,mem_preimage]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k*g,by simpa [mul_smul] using hk⟩
    rintro ⟨k,hk⟩
    exact ⟨k*g⁻¹,by simpa [mul_smul] using hk⟩
  intro bad
  obtain ⟨x,hx⟩ := hu
  have ne : V.Nonempty :=
    ⟨x,mem_iUnion.mpr ⟨1,show (1 : Move) • x ∈ u.val by simpa using hx⟩⟩
  obtain ⟨_,h,k⟩ := (dense_of_mem_residual bad).inter_open_nonempty _ op ne
  exact k h

include pr in
theorem pair_orbit :
    ∃ β : Move → Algebra Z T ≃o Algebra Z T,
      (∀ g p, β g (cone p) = cone (movePair g p)) ∧
      ∀ x, (⨆ g, β g x) = f (project f x) := by
  choose β hb using fun g => lift_cones (movePair (Z := Z) (T := T) g)
  refine ⟨β,hb,fun x => le_antisymm ?_ ?_⟩
  · apply iSup_le
    intro g
    rw [← project_le,pr]
    exact projection_move g _ (hb g) x
  rw [pr,projection,_root_.map_iSup₂]
  apply iSup₂_le
  intro p hp
  apply (cone_span _).2
  rintro _ ⟨le,q,rfl⟩
  apply cone_le_iSup_iff.mpr
  intro r hr
  let u : OpenPart Z := ⟨p.val.1,p.property.1⟩
  obtain ⟨y,hy,gy⟩ := (dense_of_mem_residual (orbit_open u p.property.2.1)).inter_open_nonempty
    _ r.property.1 r.property.2.1
  obtain ⟨g,hg⟩ := mem_iUnion.mp gy
  let t : Pair Z T := ⟨(r.val.1 ∩ (pull g u).val,r.val.2),
    r.property.1.inter (pull g u).property,⟨y,hy,hg⟩,r.property.2.2⟩
  have tp : t ≤ movePair g p := ⟨inter_subset_right,hr.2.trans (pair_below f pr q le)⟩
  refine ⟨t,⟨inter_subset_left,le_rfl⟩,g,(cone_mono tp).trans ?_⟩
  rw [← hb]
  exact (β g).monotone hp

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
