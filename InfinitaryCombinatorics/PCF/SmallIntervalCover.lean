import InfinitaryCombinatorics.PCF.CoveringHulls
import InfinitaryCombinatorics.PCF.RevisedPower

/-!
# The small-interval formula for the cofinality of [μ]^κ

Abraham–Magidor, *Cardinal Arithmetic*, Lemma 5.10 and Theorem 5.11.
Both the covering-number and the actual inclusion-order presentations
are given. The product may have repeated factors; successor coordinates
above κ⁺ suffice for the upper bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {a : I → Cardinal.{u}} {κ θ M μ : Cardinal.{u}}

/-- The actual inclusion order on subsets of size exactly κ. -/
abbrev FixedSets (X : Type u) (κ : Cardinal.{u}) := {S : Set X // #S = κ}

/-- A nonempty target covered by fewer than two blocks is contained in one. -/
theorem single_block {S : Set X} {P : Set (Set X)} (h : S.Nonempty)
    (e : ∃ F : Set (Set X), F ⊆ P ∧ #F < 2 ∧ S ⊆ ⋃₀ F) : ∃ C ∈ P, S ⊆ C := by
  obtain ⟨F,hF,hf,he⟩ := e
  have h1 : F.Subsingleton := mk_le_one_iff_set_subsingleton.mp
    (le_of_not_gt fun h' => hf.not_ge (two_le_iff_one_lt.mpr h'))
  obtain ⟨x,hx⟩ := h
  obtain ⟨C,hC,_⟩ := mem_sUnion.mp (he hx)
  refine ⟨C,hF hC,fun y hy => ?_⟩
  obtain ⟨D,hD,hy'⟩ := mem_sUnion.mp (he hy)
  exact h1 hD hC ▸ hy'

theorem cover_iff_blocks (hk : ℵ₀ ≤ κ) (hx : κ ≤ #X) :
    CoverBound X κ κ 2 M ↔ ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C ≤ κ) ∧
      ∀ S : Set X, #S ≤ κ → ∃ C ∈ P, S ⊆ C := by
  constructor
  · rintro ⟨P,hP,hb,h⟩
    obtain ⟨x⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le (hk.trans hx)).ne'
    refine ⟨P,hP,hb,fun S hS => ?_⟩
    obtain ⟨C,hC,he⟩ := single_block (insert_nonempty x S)
      (h _ (mk_insert_le.trans ((add_le_add hS (le_refl 1)).trans_eq (add_one_eq hk))))
    exact ⟨C,hC,(subset_insert x S).trans he⟩
  rintro ⟨P,hP,hb,h⟩
  refine ⟨P,hP,hb,fun S hS => ?_⟩
  obtain ⟨C,hC,he⟩ := h S hS
  exact ⟨{C},singleton_subset_iff.mpr hC,by simp,by simpa using he⟩

theorem fixedSets_cof (hk : ℵ₀ ≤ κ) (hx : κ ≤ #X) :
    Order.cof (FixedSets X κ) = covSize X κ κ 2 := by
  have h := covSize_spec (X := X) (κ := κ) le_rfl one_lt_two
  apply le_antisymm
  · obtain ⟨P,hP,hb,h'⟩ := (cover_iff_exact_size hk hx).mp h.1
    let f (c : P) : FixedSets X κ := ⟨c.val,hb _ c.property⟩
    suffices IsCofinal (range f) from (Order.cof_le this).trans (mk_range_le.trans hP)
    intro s
    have hs := mk_ne_zero_iff.mp ((aleph0_pos.trans_le hk).trans_eq s.property.symm).ne'
    obtain ⟨C,hC,he⟩ := single_block (Set.nonempty_coe_sort.mp hs) (h' _ s.property)
    exact ⟨_,mem_range_self (⟨C,hC⟩ : P),he⟩
  obtain ⟨P,hP,hp⟩ := Order.exists_cof_eq (FixedSets X κ)
  apply h.2
  apply (cover_iff_exact_size hk hx).mpr
  refine ⟨Subtype.val '' P,mk_image_le.trans_eq hp,?_,fun S hS => ?_⟩
  · rintro _ ⟨C,_,rfl⟩
    exact C.property
  obtain ⟨C,hC,he⟩ := hP ⟨S,hS⟩
  exact ⟨{C.val},singleton_subset_iff.mpr (mem_image_of_mem _ hC),by simp,by
    rw [sUnion_singleton]
    exact he⟩

/-- Any single-block cover bounds the cofinality of every product
on at most θ coordinates in the indicated interval. -/
theorem CoverBound.pointwise_le [Nonempty I] (hc : CoverBound X κ θ 2 M)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ θ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X) : Order.cof (Section a) ≤ M := by
  classical
  obtain ⟨P,hP,hb',h⟩ := hc
  let e := fun i => Classical.choice (show Nonempty (Point (a i) ↪ X) from
    (mk_ord_toType _).trans_le (hb i))
  choose f hf using fun c : P => fun i => strict_bound (hr i)
    ((mk_preimage_of_injective (e i) c.val (e i).injective).trans_lt
      ((hb' _ c.property).trans_lt (ha i))) Subtype.val
  suffices IsCofinal (range f) from (Order.cof_le this).trans (mk_range_le.trans hP)
  intro g
  obtain ⟨C,hC,he⟩ := single_block (range_nonempty (fun i => e i (g i)))
    (h _ (mk_range_le.trans hi))
  exact ⟨_,mem_range_self (⟨C,hC⟩ : P),fun i =>
    (hf ⟨C,hC⟩ i ⟨g i,he (mem_range_self i)⟩).le⟩

/-- Each κ⁺-sized block has a cofinal family of at most κ⁺ many
κ-small subblocks, including when κ is singular. -/
theorem successor_blocks (hk : ℵ₀ ≤ κ) (C : Set X) (hc : #C ≤ Order.succ κ) :
    ∃ R : Set (Set X), #R ≤ Order.succ κ ∧ (∀ D ∈ R, #D ≤ κ) ∧
      ∀ S ⊆ C, #S ≤ κ → ∃ D ∈ R, S ⊆ D := by
  obtain ⟨e⟩ := (show Nonempty (C ↪ Point (Order.succ κ)) from
    hc.trans_eq (mk_ord_toType _).symm)
  let p (t : Point (Order.succ κ)) : Set X := Subtype.val '' (e ⁻¹' Iio t)
  refine ⟨range p,mk_range_le.trans_eq (mk_ord_toType _),?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact mk_image_le.trans ((mk_preimage_of_injective e _ e.injective).trans
      (Order.lt_succ_iff.mp (initial_small t)))
  intro S hs hS
  obtain ⟨t,ht⟩ := strict_bound (isRegular_succ hk) (Order.lt_succ_iff.mpr hS)
    (fun x : S => e ⟨x.val,hs x.property⟩)
  exact ⟨_,mem_range_self t,fun x hx => ⟨⟨x,hs hx⟩,ht ⟨x,hx⟩,rfl⟩⟩

/-- Refine each large block separately, with the same global budget M. -/
theorem blocks_refine {P : Set (Set X)} (hm : ℵ₀ ≤ M) (hp : #P ≤ M)
    (h : ∀ S : Set X, #S ≤ θ → ∃ C ∈ P, S ⊆ C)
    (hr : ∀ C ∈ P, ∃ R : Set (Set X), #R ≤ M ∧ (∀ D ∈ R, #D ≤ κ) ∧
      ∀ S ⊆ C, #S ≤ θ → ∃ D ∈ R, S ⊆ D) :
    CoverBound X κ θ 2 M := by
  choose R hR hb hsub using fun c : P => hr _ c.property
  refine ⟨⋃ c, R c,union_size hm hp hR,?_,fun S hS => ?_⟩
  · intro D hD
    obtain ⟨c,hc⟩ := mem_iUnion.mp hD
    exact hb c _ hc
  obtain ⟨C,hC,he⟩ := h S hS
  obtain ⟨D,hD,hd⟩ := hsub ⟨C,hC⟩ _ he hS
  exact ⟨{D},singleton_subset_iff.mpr (mem_iUnion.mpr ⟨_,hD⟩),by simp,by simpa using hd⟩

/-- Pull back a cover along a cardinal comparison, without changing the
allowed number of covering pieces. -/
theorem CoverBound.pullback {Y : Type u} {σ : Cardinal.{u}}
    (h : CoverBound Y κ θ σ M) (hx : #X ≤ #Y) :
    CoverBound X κ θ σ M := by
  obtain ⟨e⟩ := (le_def _ _).mp hx
  obtain ⟨P,hP,hb,hcov⟩ := h
  refine ⟨Set.preimage e '' P,mk_image_le.trans hP,?_,fun S hS => ?_⟩
  · rintro _ ⟨C,hC,rfl⟩
    exact (mk_preimage_of_injective e _ e.injective).trans (hb _ hC)
  obtain ⟨F,hF,hf,hs⟩ := hcov (e '' S) (mk_image_le.trans hS)
  refine ⟨Set.preimage e '' F,image_mono hF,mk_image_le.trans_lt hf,fun x hx => ?_⟩
  obtain ⟨C,hC,hx'⟩ := mem_sUnion.mp (hs (mem_image_of_mem _ hx))
  exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ hC,hx'⟩

/-- Successor step in the *exponent* with a single containing block. -/
theorem CoverBound.of_succ_blocks (h : CoverBound X (Order.succ κ) (Order.succ κ) 2 M)
    (hk : ℵ₀ ≤ κ) (hx : κ < #X) (hm : κ < M) :
    CoverBound X κ κ 2 M := by
  obtain ⟨P,hP,hb,hcov⟩ := (cover_iff_blocks (hk.trans (Order.le_succ _))
    (Order.succ_le_iff.mpr hx)).mp h
  refine blocks_refine (hk.trans hm.le) hP (fun S hS =>
    hcov S (hS.trans (Order.le_succ _))) ?_
  intro C hC
  obtain ⟨R,hr,hd,he⟩ := successor_blocks hk C (hb _ hC)
  exact ⟨R,hr.trans (Order.succ_le_iff.mpr hm),hd,he⟩

/-- The factor κ⁺ itself need not occur: first remove all copies of it,
then pass from κ⁺-sized targets to κ-sized targets. -/
theorem small_interval_cover (hk : ℵ₀ ≤ κ) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    covSize X κ κ 2 = Order.cof (Section a) := by
  let δ := Order.succ κ
  have hd : δ.IsRegular := isRegular_succ hk
  have hu : ℵ₀ < δ := hk.trans_lt (Order.lt_succ _)
  obtain ⟨j,hj⟩ := hall δ le_rfl hx
  have hj' : δ < a j := (Order.lt_succ δ).trans_eq hj.symm
  letI : Nonempty I := ⟨j⟩
  have h := covSize_spec (X := X) (κ := κ) le_rfl one_lt_two
  refine le_antisymm (h.2 ?_) (CoverBound.pointwise_le h.1 hr hi ha hb)
  let T := {i | δ < a i}
  let b (i : T) := a i.val
  letI : Nonempty T := ⟨⟨j,hj'⟩⟩
  have hr' (i : T) : (b i).IsRegular := hr i.val
  have hi' : #T < δ := (mk_set_le T).trans_lt (hi.trans_lt (Order.lt_succ _))
  have ha' (i : T) : δ < b i := i.property
  have ht' : ∀ ν, δ ≤ ν → ν < #X → Order.succ ν ∈ range b := by
    intro ν hν hv
    obtain ⟨i,he⟩ := hall _ hν hv
    exact ⟨⟨i,(hν.trans_lt (Order.lt_succ _)).trans_eq he.symm⟩,he⟩
  have hpc := (pointwise_maximum hr' (fun i => hi'.trans (ha' i))).1
  obtain ⟨U,hu',_,ht⟩ := (possible_restrict_iff hr T).mp hpc
  have hm : Possible a (Order.cof (Section b)) := ⟨hpc.1,U,hu',ht⟩
  obtain ⟨P,hP,hb',hcov⟩ := characteristic_blocks hr' hd hu hi' ha' hx.le
    (fun i => hb i.val) ht'
  have hl : CoverBound (Point #X) δ δ 2 (Order.cof (Section a)) :=
    (cover_iff_blocks hd.aleph0_le (hx.le.trans_eq (mk_ord_toType _).symm)).mpr
      ⟨P,hP.trans hm.le_pointwise,hb',hcov⟩
  exact (hl.pullback (mk_ord_toType #X).ge).of_succ_blocks hk
    ((Order.lt_succ _).trans hx) ((ha j).trans_le (possible_coordinate a hr j).le_pointwise)

/-- Abraham–Magidor, Theorem 5.11, in the inclusion-order formulation.
Allow repetitions and even omit the minimum of the regular interval. -/
theorem small_interval_max (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    IsGreatest {τ | Possible a τ} (Order.cof (FixedSets X κ)) := by
  have hs := hx.isSuccLimit.succ_lt hl
  obtain ⟨i,_⟩ := hall _ le_rfl hs
  letI : Nonempty I := ⟨i⟩
  rw [fixedSets_cof hk hl.le,small_interval_cover hk hs hr hi ha (fun j => (hb j).le) hall]
  exact ⟨(pointwise_maximum hr (fun j => hi.trans_lt (ha j))).1,
    fun _ h => Possible.le_pointwise h⟩

end InfinitaryCombinatorics.PCF
