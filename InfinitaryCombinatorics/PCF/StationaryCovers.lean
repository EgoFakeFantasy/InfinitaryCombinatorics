import InfinitaryCombinatorics.PCF.ClubRepresentation
import InfinitaryCombinatorics.PCF.StrictCovPP
import InfinitaryCombinatorics.PCF.CoveringHulls

/-!
# From stationary many local covers to one global block

Matet, *Large cardinals and covering numbers*, Proposition 3.3
(after Liu), using the prescribed club representation.  One
regressive index bounds both the ranks of the members of a small
subfamily and their sizes.  The final diagonal step uses no
completeness of the covering multiplicity.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {X B : Type u} {κ σ μ : Cardinal.{u}} {c : Point σ → Cardinal.{u}}
  {i : Point σ}

/-- Filtration of a single prefix of the local enumeration. -/
theorem prefix_filtration (hc : Monotone c) (hi : ∀ j, ℵ₀ ≤ c j)
    (hlim : c i ≤ ⨆ j : Iio i, c j.val) (hB : #B ≤ c i)
    (p : B → Set X) (hp : ∀ b, #(p b) < c i) :
    ∃ V : Point σ → Set X, (∀ k, #(V k) ≤ c k) ∧
      ∀ T : Set B, #T < Order.cof (Iio i) → ∃ k < i, ∀ b ∈ T, p b ⊆ V k := by
  classical
  obtain ⟨e⟩ := (le_def _ _).mp (hB.trans_eq (mk_ord_toType _).symm)
  let good (k) := {b : B | #(Iio (e b)) < c k ∧ #(p b) < c k}
  have hsize (k) : #(good k) ≤ c k := by
    by_cases h : c k ≤ c i
    · obtain ⟨d,hd⟩ := initial_chart h
      have he : MapsTo e (good k) (range d) := fun b hb => (hd _).mpr hb.1
      exact (mk_le_of_injective (he.restrict_inj.mpr e.injective.injOn)).trans
        (mk_range_le.trans_eq (mk_ord_toType _))
    exact (mk_set_le _).trans (hB.trans (le_of_not_ge h))
  refine ⟨fun k => ⋃ b : good k, p b.val,fun k =>
    union_size (hi k) (hsize k) (fun b => b.property.2.le),?_⟩
  have ht (b : B) : ∃ j : Iio i, b ∈ good j.val := by
    by_contra! hn
    have hle : (⨆ j : Iio i, c j.val) ≤ max #(Iio (e b)) #(p b) := by
      apply ciSup_le'
      intro j
      exact le_of_not_gt fun h => hn j (max_lt_iff.mp h)
    exact (max_lt (initial_small (e b)) (hp b)).not_ge (hlim.trans hle)
  choose t h using ht
  intro T hT
  have hn : ¬ IsCofinal (t '' T) := fun he =>
    hT.not_ge ((Order.cof_le he).trans mk_image_le)
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  refine ⟨k.val,k.property,fun b hb => ?_⟩
  have hl := hc (hk _ (mem_image_of_mem t hb) : t b < k).le
  exact subset_iUnion (fun y : good k.val => p y.val)
    ⟨b,((h b).1.trans_le hl),((h b).2.trans_le hl)⟩

/-- Each local target of size below σ fits below some cutoff. After
raising that cutoff arbitrarily, it still fits in one earlier block. -/
theorem StrictCoverBound.local_envelopes (hc : Monotone c) (hi : ∀ j, ℵ₀ ≤ c j)
    (hlim : c i ≤ ⨆ j : Iio i, c j.val) (hκ : κ ≤ c i) (hk : κ ≤ Order.cof (Iio i))
    (h : StrictCoverBound X (c i) σ κ (Order.succ (c i))) (e : X → B) :
    ∃ Y : Point (Order.succ (c i)) → Point σ → Set B,
      (∀ t k, #(Y t k) ≤ c k) ∧ ∀ A : Set X, #A < σ →
        ∃ t, ∀ u ≥ t, ∃ k < i, e '' A ⊆ Y u k := by
  classical
  obtain ⟨P,hP,hb,hcov⟩ := h
  obtain ⟨r⟩ := (le_def _ _).mp (hP.trans_eq (mk_ord_toType _).symm)
  let T (t) := {p : P | r p < t}
  have ht (t) : #(T t) ≤ c i := by
    have him : MapsTo r (T t) (Iio t) := fun _ h => h
    exact (mk_le_of_injective (him.restrict_inj.mpr r.injective.injOn)).trans
      (Order.lt_succ_iff.mp (initial_small t))
  choose Y hY h using fun t => prefix_filtration hc hi hlim (ht t)
    (fun p : T t => e '' p.val.val) (fun p => mk_image_le.trans_lt (hb _ p.val.property))
  refine ⟨Y,hY,fun A ha => ?_⟩
  obtain ⟨Q,hQ,hq,hA⟩ := hcov A ha
  have hs := hq.trans_le (hκ.trans (Order.le_succ _))
  obtain ⟨t,ht⟩ := strict_bound (isRegular_succ (hi i)) hs
    (fun q : Q => r ⟨q.val,hQ q.property⟩)
  refine ⟨t,fun u hu => ?_⟩
  let g (q : Q) : T u := ⟨⟨q.val,hQ q.property⟩,(ht q).trans_le hu⟩
  obtain ⟨k,hk',hs'⟩ := h u (range g) (mk_range_le.trans_lt (hq.trans_le hk))
  refine ⟨k,hk',?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,hxp⟩ := mem_sUnion.mp (hA hx)
  exact hs' _ (mem_range_self (f := g) ⟨p,hp⟩) (mem_image_of_mem e hxp)

/-- Liu–Matet stationary reflection of covers.  The input on the
stationary set uses < κ blocks of size < c i, each for a target of
size < σ. The output uses **one** block of size < μ and works for
targets of size ≤ σ. Regularity of κ is not needed. -/
theorem stationary_cover_bound (hm : μ.IsSingular) (hs : σ.IsRegular)
    (hu : ℵ₀ < σ) (hκ : κ ≤ σ) (hc : Monotone c) (hi : ∀ i, σ ≤ c i)
    (ha : Factors (fun i => Order.succ (c i)) μ)
    (hcont : ∀ i ∈ PcfProject.StrictLimitPoints (univ : Set (Point σ)),
      c i ≤ ⨆ j : Iio i, c j.val)
    {S : Set (Point σ)} (hS : Stationary S)
    (hcf : ∀ i ∈ S, κ ≤ Order.cof (Iio i))
    (hloc : ∀ i ∈ S, StrictCoverBound (Point (c i)) (c i) σ κ (Order.succ (c i))) :
    StrictCoverBound (Point μ) μ (Order.succ σ) 2 (Order.succ μ) := by
  classical
  letI := point_nonempty hs
  letI := Cardinal.noMaxOrder hs.aleph0_le
  have hn : Order.cof (Point σ) ≠ ℵ₀ := ((Ordinal.cof_toType _).trans hs.cof_ord).trans_ne hu.ne'
  have hb (i) : c i < μ := (Order.lt_succ _).trans (ha.below i)
  have hσ : σ < μ := (hi (Classical.arbitrary _)).trans_lt (hb _)
  have hcl := PcfProject.strictLimitPoints_isClub hn
    (show IsCofinal (univ : Set (Point σ)) from fun i => ⟨i,mem_univ _,le_rfl⟩)
  obtain ⟨C,hC,hmax,_,_⟩ := club_representation hm hs hu hi ha hcont
  let a (i : C) := Order.succ (c i.val)
  have hcc := (mk_set_le C).trans_eq (mk_ord_toType σ)
  have hsmall (i : C) : #C < a i := hcc.trans_lt (Order.lt_succ_of_le (hi i.val))
  have hcof : Order.cof (Section a) = Order.succ μ :=
    pointwise_cof (fun i : C => ha.regular i.val) hsmall hmax.1 (fun _ h => hmax.2 h)
  obtain ⟨D,hD,hd⟩ := Order.exists_cof_eq (Section a)
  choose e he using fun i => initial_chart (hb i).le
  let good (i : C) := i.val ∈ S ∧
    i.val ∈ PcfProject.StrictLimitPoints (univ : Set (Point σ))
  have loc (i : C) :
      ∃ Y : Point (a i) → Point σ → Set (Point μ),
        (∀ t k, #(Y t k) ≤ c k) ∧ (good i → ∀ A : Set (Point (c i.val)), #A < σ →
          ∃ t, ∀ u ≥ t, ∃ k < i.val, e i.val '' A ⊆ Y u k) := by
    by_cases hg : good i
    · obtain ⟨Y,hY,hcover⟩ := (hloc i.val hg.1).local_envelopes hc
        (fun j => hs.aleph0_le.trans (hi j)) (hcont _ hg.2) (hκ.trans (hi _))
        (hcf _ hg.1) (e i.val)
      exact ⟨Y,hY,fun _ => hcover⟩
    exact ⟨fun _ _ => ∅,by simp,fun h => (hg h).elim⟩
  choose Y hY hloc' using loc
  let Z (p : D × Point σ) := ⋃ i : C, Y i (p.1.val i) p.2
  have hz (p) : #(Z p) < μ :=
    (union_size (hs.aleph0_le.trans (hi p.2)) (hcc.trans (hi p.2))
      (fun i => hY i (p.1.val i) p.2)).trans_lt (hb _)
  refine ⟨range Z,mk_range_le.trans ?_,forall_mem_range.mpr hz,fun A hA => ?_⟩
  · rw [mk_prod,lift_id,lift_id,hd,hcof,mk_ord_toType]
    exact (mul_le_mul_right (hσ.le.trans (Order.le_succ μ)) _).trans_eq
      (mul_eq_self (hm.aleph0_le.trans (Order.le_succ _)))
  obtain ⟨j⟩ := (le_def _ _).mp ((Order.lt_succ_iff.mp hA).trans_eq (mk_ord_toType _).symm)
  let U (i) : Set (Point μ) := Subtype.val '' (j ⁻¹' Iio i)
  have hU (i) : #(U i) < σ :=
    mk_image_le.trans_lt ((mk_preimage_of_injective _ _ j.injective).trans_lt (initial_small i))
  have cuts (i : C) : ∃ t : Point (a i), good i → ∀ u ≥ t,
      ∃ k < i.val, e i.val '' (e i.val ⁻¹' U i.val) ⊆ Y i u k := by
    by_cases hg : good i
    · obtain ⟨t,ht⟩ := hloc' i hg (e i.val ⁻¹' U i.val)
        ((mk_preimage_of_injective _ _ (e i.val).injective).trans_lt (hU i.val))
      exact ⟨t,fun _ => ht⟩
    exact ⟨Ordinal.ToType.mk ⟨0,(ha.regular i.val).ord_pos⟩,fun h => (hg h).elim⟩
  choose t ht using cuts
  obtain ⟨f,hf,htf⟩ := hD t
  let d : D := ⟨f,hf⟩
  suffices ∃ k, A ⊆ Z (d,k) by
    obtain ⟨k,hk⟩ := this
    exact ⟨{Z (d,k)},singleton_subset_iff.mpr (mem_range_self _),by simp,by simpa using hk⟩
  by_contra! hx
  choose x hx hmiss using fun k => Set.not_subset.mp (hx k)
  choose b hbig using fun k => ha.tend (Order.succ #(Iio (x k)))
    (hm.isSuccLimit.succ_lt (initial_small _))
  choose r hr using fun k => exists_gt (max (b k) (j ⟨x k,hx k⟩))
  have hdiag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hn
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular hs)
    (fun k => Ici (r k)) (fun _ => PcfProject.isClub_Ici _)
  obtain ⟨i,his,hic,hil,hit⟩ := hS (C ∩ (_ ∩ _)) (hC.inter hn (hcl.inter hn hdiag))
  let idx : C := ⟨i,hic⟩
  obtain ⟨k,hki,hsub⟩ := ht idx ⟨his,hil⟩ _ (htf idx)
  have hlt := (hr k).trans_le (hit k hki)
  have hxi : x k ∈ U i := ⟨⟨x k,hx k⟩,(le_max_right _ _).trans_lt hlt,rfl⟩
  obtain ⟨y,hy⟩ := (he i (x k)).mpr
    (Order.succ_lt_succ_iff.mp (hbig k i ((le_max_left _ _).trans hlt.le)))
  exact hmiss k (mem_iUnion.mpr ⟨idx,hsub ⟨y,by change e i y ∈ U i; rwa [hy],hy⟩⟩)

/-- Matet, Proposition 3.3, with strict covering parameters on both
sides and the matching lower bound obtained from representability. -/
theorem stationary_cover_eq (hm : μ.IsSingular) (he : μ.ord.cof = σ)
    (hu : ℵ₀ < σ) (hk : ℵ₀ ≤ κ) (hκ : κ < σ)
    (hc : Monotone c) (hi : ∀ i, σ ≤ c i)
    (ha : Factors (fun i => Order.succ (c i)) μ)
    (hcont : ∀ i ∈ PcfProject.StrictLimitPoints (univ : Set (Point σ)),
      c i ≤ ⨆ j : Iio i, c j.val)
    {S : Set (Point σ)} (hS : Stationary S)
    (hcf : ∀ i ∈ S, κ ≤ Order.cof (Iio i))
    (hloc : ∀ i ∈ S, strictCov (Point (c i)) (c i) σ κ ≤ Order.succ (c i)) :
    strictCov (Point μ) μ (Order.succ σ) 2 = Order.succ μ := by
  have hs : σ.IsRegular := he ▸ isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  have hle := Order.succ_le_iff.mpr (he.symm.trans_lt hm.cof_ord_lt)
  apply le_antisymm
  · apply (strictCov_spec hle one_lt_two).2
    apply stationary_cover_bound hm hs hu hκ.le hc hi ha hcont hS hcf
    intro i his
    obtain ⟨P,hP,hb,h⟩ := (strictCov_spec (X := Point (c i)) (hi i)
      (one_lt_aleph0.trans_le hk)).1
    exact ⟨P,hP.trans (hloc i his),hb,h⟩
  exact (GammaRepresentable.succ hm ((show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans (hu.le.trans_eq he.symm))
    (he.trans_lt (Order.lt_succ _))).le_pp.trans
      (pp_le_strictCov (mk_ord_toType _) hle one_lt_two)

end InfinitaryCombinatorics.PCF
