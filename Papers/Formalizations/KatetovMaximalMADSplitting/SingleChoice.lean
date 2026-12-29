import Formalizations.KatetovMaximalMADSplitting.TailAvoid
import Formalizations.KatetovMaximalMADSplitting.StageSetExtension

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

variable {E : SIndex → Set ℕ} (a : Stage E)

/-- A literal sparse subset and its old-map records from the single-set
selection. We keep the original subset as well as the finite-error class
used by the algebraic extension. -/
structure SingleChoice (X : Set ℕ) where
  f : ℕ → ℕ
  mono : StrictMono f
  subset : range f ⊆ X
  orthogonal : range f ∈ Orthogonal a.family
  W : Set a.P
  Wsmall : #W < R0.splittingNumber
  active : ∀ q ∈ W, AlmostSubset (range f) (range (a.M.repr q))
  inactive : ∀ q ∉ W, (a.M.repr q ⁻¹' range f).Finite
  label : a.P → Label
  carries : ∀ q ∈ W, (label q).Carries E (a.M.repr q ⁻¹' range f)
  fresh : ∀ q ∈ W, label q ∉ a.labels
  sparse : ∀ q ∈ W, ∃ N, ∀ n ≥ N, a.M.repr q n < f n
  independent : ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
    ((a.M.repr p ⁻¹' range f) ∩ (a.M.repr q ⁻¹' range f)).Finite

theorem range_almost_of_eventually {f : ℕ → ℕ} {U : Set ℕ}
    (h : ∃ N, ∀ n ≥ N, f n ∈ U) : AlmostSubset (range f) U := by
  obtain ⟨N,hN⟩ := h
  apply ((finite_lt_nat N).image f).subset
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  exact ⟨n,lt_of_not_ge (fun h => hn (hN n h)),rfl⟩

theorem BranchRead.diagonal_tailAvoid {J : SetIdeal ℕ} (b : BranchRead a J)
    {f : ℕ → ℕ} (hf : ∀ n, f n ∈ b.mask n)
    {U : Set ℕ} (hU : b.TailAvoid U) : (range f ∩ U).Finite := by
  obtain ⟨N,F,hF,hN⟩ := hU
  apply (((finite_lt_nat N).image f).union hF).subset
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  by_cases h : n < N
  · exact Or.inl ⟨n,h,rfl⟩
  · exact Or.inr (hN n (Nat.le_of_not_gt h) ⟨hf n,hn⟩)

theorem singleChoice_from_read (hsb : R0.splittingNumber ≤ Invariants.boundingNumber)
    (X : Set ℕ) (b : BranchRead a (generatedIdeal a.family)) (hb : ∀ n, b.mask n ⊆ X) :
    Nonempty (SingleChoice a X) := by
  classical
  have hD (n : ℕ) : (b.mask n).Infinite := fun hf =>
    b.positive n (inIdeal_of_finite _ hf)
  obtain ⟨f,hf,hfn,hsparse,hind⟩ := sparse_diagonal_lt_b a.M b.W (b.Wsmall.trans_le hsb) b.mask hD
  have hsub : range f ⊆ X := by
    rintro _ ⟨n,rfl⟩
    exact hb n (hfn n)
  have horth : range f ∈ Orthogonal a.family := fun C hC =>
    BranchRead.diagonal_tailAvoid a b hfn (b.actor_tail hC)
  refine ⟨⟨f,hf,hsub,horth,b.W,b.Wsmall,?_,?_,b.label,?_,?_,hsparse,hind⟩⟩
  · intro q hq
    obtain ⟨N,hN⟩ := b.range_tail q hq
    exact range_almost_of_eventually ⟨N,fun n hn => hN n hn (hfn n)⟩
  · intro q hq
    have hfin := BranchRead.diagonal_tailAvoid a b hfn (b.map_inactive_tail q hq)
    exact (hfin.preimage (a.M.injective q).injOn).subset
      (fun n hn => ⟨hn,mem_range_self _⟩)
  · intro q hq i
    obtain ⟨N,hN⟩ := b.bit_tail q hq i
    have h := range_almost_of_eventually ⟨N,fun n hn => hN n hn (hfn n)⟩
    have hp := h.preimage (a.M.injective q).injOn
    change AlmostSubset (a.M.repr q ⁻¹' range f)
      (a.M.repr q ⁻¹' (a.M.repr q '' side (E i.val) ((b.label q).bit i))) at hp
    rwa [preimage_image_eq _ (a.M.injective q)] at hp
  · intro q hq hl
    exact b.fresh q hq _ hl (Label.extends_refl _)

theorem singleChoice_exists (hs : R0.splittingNumber = ℵ₁) (ha : a.Small)
    (Epos : PositiveSplitters (range E)) (X : Set ℕ) (hX : ¬ InIdeal a.family X) :
    Nonempty (SingleChoice a X) := by
  classical
  let J := generatedIdeal a.family
  have hSplit (n : Node a.M J E) (q : a.P) (hq : q ∈ n.active) :
      ∃ i, n.CanSplit a.M J E q i := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := positive_split_active a.M a.seeds Epos a.seedInd q
      (show ¬ InIdeal a.family n.mask from n.positive) (n.range_contains q hq)
    exact ⟨i,hi⟩
  obtain ⟨b,hb⟩ := Stage.branchRead_exists a J (fun _ h => h) hs ha X hX hSplit
  exact singleChoice_from_read a (by rw [hs]; exact aleph_one_le_iff.mpr Invariants.aleph0_lt_boundingNumber) X b hb

namespace SingleChoice
variable {a : Stage E} {X : Set ℕ} (s : SingleChoice a X)

noncomputable def map : MapClass := MapClass.ofIncreasing s.f s.mono

theorem rangeEq : SetEqFin (range s.map.repr) (range s.f) := by
  simpa only [map,← image_univ] using (MapClass.repr_ofIncreasing s.f s.mono).image (univ : Set ℕ)

theorem inactive_repr (q : a.P) (hq : q ∉ s.W) :
    (a.M.repr q ⁻¹' range s.map.repr).Finite := by
  have he := SetEqFin.preimage s.rangeEq (a.M.injective q)
  exact (he.1.union (s.inactive q hq)).subset (fun n hn =>
    by_cases (fun h : n ∈ a.M.repr q ⁻¹' range s.f => Or.inr h)
      (fun h => Or.inl ⟨hn,h⟩))

noncomputable def extensionData : ExtensionData a.P a.M where
  compatible := a.compatible
  seeds := a.seeds
  seedAD := a.seedInd
  g := s.map
  orthog := fun A hA => by
    have he := SetEqFin.inter s.rangeEq (⟨AlmostSubset.refl A,AlmostSubset.refl A⟩ : SetEqFin A A)
    exact not_infinite.mp (fun h => (SetEqFin.infinite_iff he).mp h (s.orthogonal A hA))
  decides := fun q => by
    classical
    by_cases hq : q ∈ s.W
    · exact Or.inl (s.rangeEq.1.trans (s.active q hq))
    · right
      apply (s.inactive_repr q hq).image (a.M.repr q) |>.subset
      rintro _ ⟨hx,⟨n,rfl⟩⟩
      exact ⟨n,hx,rfl⟩
  sparse := fun q hq => by
    have hm : q ∈ s.W := by
      by_contra hn
      have he := s.inactive_repr q hn
      have hr : (range s.map.repr).Infinite :=
        infinite_range_of_injective s.map.strictMono_repr.injective
      apply hr
      apply (hq.union (he.image (a.M.repr q))).subset
      intro n hn'
      by_cases hh : n ∈ range (a.M.repr q)
      · obtain ⟨k,rfl⟩ := hh
        exact Or.inr ⟨k,hn',rfl⟩
      · exact Or.inl ⟨hn',hh⟩
    obtain ⟨N,hN⟩ := s.sparse q hm
    obtain ⟨K,hK⟩ := (MapClass.repr_ofIncreasing s.f s.mono).bddAbove
    refine ⟨max N K+1,fun n hn => ?_⟩
    have he : s.map.repr n = s.f n := by
      by_contra hc
      have hh := hK (show n ∈ {n | s.map.repr n ≠ s.f n} from hc)
      omega
    rw [he]
    exact hN n (by omega)
  independent := fun p q hn => by
    classical
    by_cases hp : p ∈ s.W
    · by_cases hq : q ∈ s.W
      · have he := SetEqFin.inter (SetEqFin.preimage s.rangeEq (a.M.injective p))
          (SetEqFin.preimage s.rangeEq (a.M.injective q))
        exact not_infinite.mp (fun h => (SetEqFin.infinite_iff he).mp h (s.independent p hp q hq hn))
      · exact (s.inactive_repr q hq).subset inter_subset_right
    · exact (s.inactive_repr p hp).subset inter_subset_left

theorem active_subset : {w : a.P | s.extensionData.active w} ⊆ s.W := by
  intro q hq
  by_contra hn
  have he := s.inactive_repr q hn
  have hr : (range s.map.repr).Infinite :=
    infinite_range_of_injective s.map.strictMono_repr.injective
  apply hr
  apply (hq.union (he.image (a.M.repr q))).subset
  intro n hn'
  by_cases hh : n ∈ range (a.M.repr q)
  · obtain ⟨k,rfl⟩ := hh
    exact Or.inr ⟨k,hn',rfl⟩
  · exact Or.inl ⟨hn',hh⟩

theorem extension_label (w : {w : a.P // s.extensionData.active w}) :
    (s.label w.val).Carries E (a.M.repr w.val ⁻¹' range s.extensionData.g.repr) := by
  intro i
  exact (SetEqFin.preimage s.rangeEq (a.M.injective w.val)).1.trans
    (s.carries w.val (s.active_subset w.property) i)

theorem Wcount_of_s_eq_omega1 (hs : R0.splittingNumber = ℵ₁) : s.W.Countable :=
  le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hs ▸ s.Wsmall))

include s in
theorem single_setStep_small :
    ∃ b : Stage E, a.SetStep b X ∧ b.seeds = a.seeds ∧ b.small = a.small ∧
      #(show Set (MapClass × Label) from b.primitive \ a.primitive) < R0.splittingNumber := by
  have hW : #{w : a.P | s.extensionData.active w} < R0.splittingNumber :=
    (mk_le_mk_of_subset s.active_subset).trans_lt s.Wsmall
  obtain ⟨b,hb,hseeds,hsmall,hcard⟩ := Stage.setStep_of_extension a s.extensionData rfl hW
    (fun w => s.label w.val) s.extension_label
    (fun w => s.fresh w.val (s.active_subset w.property)) X
    (s.rangeEq.1.trans (almostSubset_of_subset s.subset))
  exact ⟨b,hb,hseeds,hsmall,hcard.trans_lt hW⟩

include s in
theorem single_setStep (hs : R0.splittingNumber = ℵ₁) :
    ∃ b : Stage E, a.SetStep b X ∧ b.seeds = a.seeds ∧ b.small = a.small ∧
      #(show Set (MapClass × Label) from b.primitive \ a.primitive) ≤ ℵ₀ := by
  have hWcount : {w : a.P | s.extensionData.active w}.Countable := (s.Wcount_of_s_eq_omega1 hs).mono s.active_subset
  have hW : #{w : a.P | s.extensionData.active w} < R0.splittingNumber :=
    hs.symm ▸ lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr hWcount)
  obtain ⟨b,hb,hseeds,hsmall,hcard⟩ := Stage.setStep_of_extension a s.extensionData rfl hW
    (fun w => s.label w.val) s.extension_label
    (fun w => s.fresh w.val (s.active_subset w.property)) X
    (s.rangeEq.1.trans (almostSubset_of_subset s.subset))
  exact ⟨b,hb,hseeds,hsmall,hcard.trans (le_aleph0_iff_set_countable.mpr hWcount)⟩

end SingleChoice

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
