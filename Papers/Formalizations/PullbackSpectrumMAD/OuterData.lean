import Formalizations.PullbackSpectrumMAD.OuterMaps

namespace PullbackSpectrumMAD
open Set Cardinal

structure OuterData {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) where
  inner : InnerData label seed t
  U : Set (Set Outer)
  Uad : AD U
  Uinv : (horizontalAction ℕ).Invariant U
  Ufin : ∀ u ∈ U, RowFinite Prod.fst u
  Uhit : ∀ s, RowFinite Prod.fst s → s.Infinite → ∃ u ∈ U, (s∩u).Infinite

theorem outerData_exists {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) : Nonempty (OuterData label seed t) := by
  obtain ⟨W⟩ := innerData_exists label seed t
  obtain ⟨U,ha,hi,hf,hh⟩ := outerTrans_family
  exact ⟨⟨W,U,ha,hi,hf,hh⟩⟩

theorem almost_image {X Y : Type} (f : X → Y) {a b : Set X}
    (h : AlmostSubset a b) : AlmostSubset (f '' a) (f '' b) :=
  (h.image f).subset (by
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,fun hb => hn ⟨x,hb,rfl⟩⟩,rfl⟩)

theorem outerLift_almost {j : ℤ} {a b : Set ℕ} (h : AlmostSubset a b) :
    AlmostSubset (outerLift j a) (outerLift j b) := almost_image _ h

namespace OuterData
variable {I L : Type} {label : L ↪ RealCode} {seed : I ↪ RealCode} {t : I → ℤ → L}
    (O : OuterData label seed t) (eS : Source ≃ ℕ) (eT : Target ≃ ℕ)

noncomputable def K (j : ℤ) : Set (Set ℕ) :=
  if j<0 then Set.image eS '' O.inner.S else Set.image eT '' O.inner.T

noncomputable def A : Set (Set Outer) := OuterActors (O.K eS eT) O.U

theorem Kneg {j : ℤ} (hj : j<0) : O.K eS eT j = Set.image eS '' O.inner.S := by simp [K,hj]

theorem Knonneg {j : ℤ} (hj : 0≤j) : O.K eS eT j = Set.image eT '' O.inner.T := by
  simp [K,not_lt.mpr hj]

theorem Kmad (j : ℤ) : MaxAD (O.K eS eT j) := by
  by_cases h : j<0
  · rw [O.Kneg eS eT h]
    exact maxAD_image eS O.inner.Smad
  · rw [O.Knonneg eS eT (le_of_not_gt h)]
    exact maxAD_image eT O.inner.Tmad

theorem Amax : MaxAD (O.A eS eT) :=
  outerActors_maxAD (O.Kmad eS eT) O.Uad O.Ufin O.Uhit

theorem level_mem {j : ℤ} {a : Set ℕ} (ha : a ∈ O.K eS eT j) :
    outerLift j a ∈ O.A eS eT := Or.inl ⟨j,a,ha,rfl⟩

theorem neg_mem {j : ℤ} (hj : j<0) {a : Set Source} (ha : a ∈ O.inner.S) :
    outerLift j (eS '' a) ∈ O.A eS eT := O.level_mem eS eT (by rw [O.Kneg eS eT hj]; exact ⟨a,ha,rfl⟩)

theorem nonneg_mem {j : ℤ} (hj : 0≤j) {a : Set Target} (ha : a ∈ O.inner.T) :
    outerLift j (eT '' a) ∈ O.A eS eT := O.level_mem eS eT (by rw [O.Knonneg eS eT hj]; exact ⟨a,ha,rfl⟩)

theorem a_image_mem (j : ℤ) {a : Set Outer} (ha : a ∈ O.A eS eT) :
    outerA eT j '' a ∈ O.A eS eT := by
  rcases ha with ⟨k,s,hs,rfl⟩|⟨u,hu,rfl⟩
  · by_cases hk : k=0
    · subst k
      rw [O.Knonneg eS eT (le_refl 0)] at hs
      obtain ⟨b,hb,rfl⟩ := hs
      rw [outerA_image_lift_zero]
      exact O.nonneg_mem eS eT (le_refl 0) (O.inner.Tshift j hb)
    · rw [outerA_image_lift_nonzero eT j hk]
      exact O.level_mem eS eT hs
  · rw [outerA_image_trim]
    exact Or.inr ⟨u,hu,rfl⟩

def BSupported (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (a b : Set Outer) : Prop :=
  (outerB eS eT ⁻¹' a).Infinite ∧ AlmostSubset (outerB eS eT ⁻¹' a) b

theorem b_level_nonzero {j : ℤ} (hj : j≠0) {a : Set ℕ} (ha : a ∈ O.K eS eT j) :
    outerLift (j-1) a ∈ O.A eS eT ∧
      BSupported eS eT (outerLift j a) (outerLift (j-1) a) := by
  have ha' : a ∈ O.K eS eT (j-1) := by
    by_cases h : j<0
    · rwa [O.Kneg eS eT (by omega : j-1<0),← O.Kneg eS eT h]
    · rwa [O.Knonneg eS eT (by omega : 0≤j-1),← O.Knonneg eS eT (by omega : 0≤j)]
  refine ⟨O.level_mem eS eT ha',?_⟩
  unfold BSupported
  rw [outerB_preimage_nonzero eS eT hj]
  exact ⟨outerLift_infinite ((O.Kmad eS eT j).1.1 a ha),subset_almost Subset.rfl⟩

theorem b_level_zero {a : Set Target} {b : Set Source}
    (h : InnerData.Supported 0 a b) (hb : b ∈ O.inner.S) :
    outerLift (-1) (eS '' b) ∈ O.A eS eT ∧
      BSupported eS eT (outerLift 0 (eT '' a)) (outerLift (-1) (eS '' b)) := by
  refine ⟨O.neg_mem eS eT (by omega) hb,?_⟩
  unfold BSupported
  rw [outerB_preimage_zero]
  exact ⟨outerLift_infinite (h.1.image eS.injective.injOn),outerLift_almost (almost_image eS h.2)⟩

theorem b_trans {u : Set Outer} (hu : u ∈ O.U) :
    trimOuter ((horizontalAction ℕ).act (-1) '' u) ∈ O.A eS eT ∧
      BSupported eS eT (trimOuter u) (trimOuter ((horizontalAction ℕ).act (-1) '' u)) := by
  let v := (horizontalAction ℕ).act (-1) '' u
  have hv : v ∈ O.U := O.Uinv u hu _
  have hf := O.Ufin v hv
  refine ⟨Or.inr ⟨v,hv,rfl⟩,?_⟩
  unfold BSupported
  rw [outerB_preimage_trans]
  change (v \ Prod.fst ⁻¹' {-1}).Infinite ∧ AlmostSubset (v \ Prod.fst ⁻¹' {-1}) (trimOuter v)
  refine ⟨?_,?_⟩
  · exact ((O.Uad.1 v hv).sdiff (hf (-1))).mono (by
      rintro x ⟨hx,hn⟩; exact ⟨hx,fun h => hn ⟨hx,h⟩⟩)
  · exact (hf 0).subset (by rintro x ⟨hx,hn⟩; exact ⟨hx.1,by
      change x.1=0
      by_contra h
      exact hn ⟨hx.1,h⟩⟩)

theorem b_support {a : Set Outer} (ha : a ∈ O.A eS eT) :
    ∃ b ∈ O.A eS eT, BSupported eS eT a b := by
  rcases ha with ⟨j,s,hs,rfl⟩|⟨u,hu,rfl⟩
  · by_cases hj : j=0
    · subst j
      rw [O.Knonneg eS eT (le_refl 0)] at hs
      obtain ⟨x,hx,rfl⟩ := hs
      rcases hx with ⟨z,hz,rfl⟩|⟨u,hu,rfl⟩
      · obtain ⟨⟨i,k⟩,rfl⟩ := hz
        have h := O.b_level_zero eS eT
          (InnerData.designated_support (label:=label) (seed:=seed) (t:=t) i k 0)
          (O.inner.S_left (O.inner.branchIn ⟨label (t i (0-k)),rfl⟩))
        exact ⟨_,h.1,h.2⟩
      · obtain ⟨w,hw,hh,_⟩ := O.inner.glued_support hu 0
        have h := O.b_level_zero eS eT hh hw
        exact ⟨_,h.1,h.2⟩
    · have h := O.b_level_nonzero eS eT hj hs
      exact ⟨_,h.1,h.2⟩
  · have h := O.b_trans eS eT hu
    exact ⟨_,h.1,h.2⟩

theorem image_preimage_outerF (n : ℕ) (a : Set Outer) :
    outerF eS eT n ⁻¹' a =
      outerA eT n '' (outerB eS eT ⁻¹' (outerA eT (-(n : ℤ)) '' a)) := by
  ext x
  constructor
  · intro hx
    refine ⟨outerA eT (-(n : ℤ)) x,?_,?_⟩
    · refine ⟨outerF eS eT n x,hx,?_⟩
      simp [outerF,outerA_comp,add_neg_cancel,outerA_zero]
    · rw [outerA_comp,neg_add_cancel,outerA_zero]
  · rintro ⟨y,⟨z,hz,he⟩,rfl⟩
    change outerA eT n (outerB eS eT (outerA eT (-(n : ℤ)) (outerA eT n y))) ∈ a
    rw [outerA_comp,add_neg_cancel,outerA_zero,← he,outerA_comp,neg_add_cancel,outerA_zero]
    exact hz

theorem f_support_of_b (n : ℕ) {a b : Set Outer}
    (h : BSupported eS eT (outerA eT (-(n : ℤ)) '' a) b) :
    (outerF eS eT n ⁻¹' a).Infinite ∧
      AlmostSubset (outerF eS eT n ⁻¹' a) (outerA eT n '' b) := by
  rw [image_preimage_outerF]
  exact ⟨h.1.image (outerAEquiv eT n).injective.injOn,almost_image _ h.2⟩

theorem f_support (n : ℕ) {a : Set Outer} (ha : a ∈ O.A eS eT) :
    ∃ b : O.A eS eT, (outerF eS eT n ⁻¹' a).Infinite ∧
      AlmostSubset (outerF eS eT n ⁻¹' a) b.val := by
  obtain ⟨b,hb,h⟩ := O.b_support eS eT (O.a_image_mem eS eT (-(n : ℤ)) ha)
  exact ⟨⟨_,O.a_image_mem eS eT n hb⟩,f_support_of_b eS eT n h⟩

noncomputable def R : SelfReduction (O.A eS eT) where
  f := outerF eS eT
  injective := outerF_injective eS eT
  π n a := (O.f_support eS eT n a.property).choose
  infinite n a := (O.f_support eS eT n a.property).choose_spec.1
  contained n a := (O.f_support eS eT n a.property).choose_spec.2

theorem R_eq_of_support (n : ℕ) {a : O.A eS eT} {b : Set Outer}
    (hb : b ∈ O.A eS eT) (h : AlmostSubset (outerF eS eT n ⁻¹' a.val) b) :
    ((O.R eS eT).π n a).val = b :=
  unique_support (O.Amax eS eT).1 ((O.R eS eT).infinite n a) ((O.R eS eT).π n a).property hb
    ((O.R eS eT).contained n a) h

end OuterData
end PullbackSpectrumMAD
