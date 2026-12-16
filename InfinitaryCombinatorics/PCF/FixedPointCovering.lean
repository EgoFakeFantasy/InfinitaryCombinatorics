import InfinitaryCombinatorics.PCF.FixedPointTailDescent

/-!
# The global countable one-block theorem under SSH

Shelah, *Cardinal Arithmetic*, Ch. IX, §1. The obstruction extraction
uses a chain of countable approximations to one model-sized set. A
short ladder for each cut is inserted gradually; there is no
assumption that a set of size `ℵ₁` has few countable subsets.

For the source orientation of Claims 1.4, 1.6 and 1.7 see also
PaperLib's ShelahClaim14, ShelahCoveringDischarge, and SkolemReduction
at commit 64ec3d3ea2ea89df05cc9e5d580645c184772d28. The proof here uses
the independent `AmpleCuts`, `SparseDominating`, and strict cover APIs.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

private theorem countable_at_aleph_one (t : Point (ℵ₁ : Cardinal.{u})) :
    Countable (Iio t) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact Order.lt_succ_iff.mp ((initial_small t).trans_eq (by rw [succ_aleph0]))

private theorem bounded_support_family (h : ShelahStrong.{u}) (hm : ℵ₁ < μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, ℵ₁ < a i) (hb : ∀ i, a i ≤ μ)
    (A : Set I) (hA : #A ≤ ℵ₁) :
    ∃ D : Set (Section a), #D ≤ Order.succ μ ∧
      ∀ g : Section a, ∃ f ∈ D, ∀ i ∈ A, g i < f i := by
  classical
  obtain ⟨D,hD,hd⟩ := h.pointwise_domination_family
    (a := fun i : A => a i.val) (aleph0_lt_aleph_one.le.trans hm.le)
    (fun i => hr i.val) (fun i => hA.trans_lt (ha i.val)) (fun i => hb i.val)
  let E (v : Section (fun i : A => a i.val)) (i : I) : Point (a i) :=
    if hi : i ∈ A then v ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  refine ⟨E '' D,(mk_image_le.trans hD),fun g => ?_⟩
  obtain ⟨v,hv,hlt⟩ := hd (fun i => g i.val)
  exact ⟨E v,mem_image_of_mem _ hv,fun i hi => by simpa only [E,dif_pos hi] using hlt ⟨i,hi⟩⟩

section Extraction
variable [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X]
  {e : X → Cardinal.{u}} {p : I → X}

/-- The elementary extraction underlying Claim 1.4, used
contrapositively. The order contains the possible upper endpoints;
a countable list of high endpoints receives one whole simultaneous
band family, not one function per endpoint. -/
theorem ShelahStrong.splice_high_tail_bands (h : ShelahStrong.{u}) (hm : ℵ₁ < μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, ℵ₁ < a i) (hb : ∀ i, a i ≤ μ)
    (hco : Order.cof X = ℵ₀) (hinj : Function.Injective p)
    (he : StrictMono e) (hpa : ∀ i, e (p i) = a i)
    (hband : ∀ K : Set X, K.Countable → (∀ x ∈ K, ℵ₁ < Order.cof (Iio x)) →
      ∃ b : K → X, (∀ x : K, b x < x.val) ∧
        CountableTailOn a μ (labelBands a (e ∘ b) (fun x : K => e x.val))) :
    CountableTailOn a μ univ := by
  classical
  let T := Point (ℵ₁ : Cardinal.{u})
  letI := Cardinal.noMaxOrder isRegular_aleph_one.aleph0_le
  letI : Nonempty T := point_nonempty isRegular_aleph_one
  obtain ⟨Z,hZ,hZn⟩ := Order.exists_cof_eq X
  have hZc : Z.Countable := Cardinal.mk_le_aleph0_iff.mp (hZn.trans hco).le
  have cofSets (x : X) : ∃ L : Set X, #L ≤ ℵ₁ ∧ L ⊆ Iio x ∧
      (Order.cof (Iio x) ≤ ℵ₁ → ∀ y < x, ∃ z ∈ L, y ≤ z) := by
    by_cases h : Order.cof (Iio x) ≤ ℵ₁
    · obtain ⟨L,hL,hn⟩ := Order.exists_cof_eq (Iio x)
      refine ⟨Subtype.val '' L,(mk_image_le.trans (hn.trans_le h)),
        by rintro _ ⟨z,_,rfl⟩; exact z.property,fun _ y hy => ?_⟩
      obtain ⟨z,hz,hz'⟩ := hL ⟨y,hy⟩
      exact ⟨z.val,mem_image_of_mem _ hz,hz'⟩
    exact ⟨∅,by simp,empty_subset _,fun e => (h e).elim⟩
  choose L hL hLlow hLco using cofSets
  have emb (x : X) : Nonempty (L x ↪ T) := (hL x).trans_eq (mk_ord_toType _).symm
  let bnd (x : X) := Classical.choice (emb x)
  let ladderPrefix (t : T) (x : X) := {y : X | ∃ hy : y ∈ L x, bnd x ⟨y,hy⟩ < t}
  have hpre (t : T) (x : X) : (ladderPrefix t x).Countable := by
    letI := countable_at_aleph_one t
    let inj (y : ladderPrefix t x) : Iio t :=
      ⟨bnd x ⟨y.val,y.property.choose⟩,y.property.choose_spec⟩
    have hinj' : Function.Injective inj := fun y z h =>
      Subtype.ext (congrArg (fun v : L x => v.val) ((bnd x).injective (congrArg Subtype.val h)))
    exact countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ((mk_le_of_injective hinj').trans
      (Cardinal.mk_le_aleph0_iff.mpr (countable_at_aleph_one t))))
  let Small := {N : Set X // N.Countable}
  let K (N : Small) := {x ∈ N.val | ℵ₁ < Order.cof (Iio x)}
  have step (N : Small) := hband (K N) (N.property.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  choose cut hcut D hD hdom using step
  let grow (t : T) (N : Small) : Small :=
    ⟨N.val ∪ range (cut N) ∪ ⋃ x : N.val, ladderPrefix t x.val, by
      haveI : Countable N.val := N.property.to_subtype
      letI : Countable (K N) := (N.property.mono (show K N ⊆ N.val from fun _ x => x.1)).to_subtype
      exact (N.property.union (countable_range _)).union (countable_iUnion fun x => hpre t x.val)⟩
  let earlier (t : T) (r : ∀ s < t, Small) : Small :=
    ⟨Z ∪ ⋃ s : Iio t, (r s.val s.property).val, by
      letI := countable_at_aleph_one t
      exact hZc.union (countable_iUnion fun s => (r s.val s.property).property)⟩
  let N : T → Small := wellFounded_lt.fix fun t r => grow t (earlier t r)
  let B (t : T) : Small := earlier t (fun s _ => N s)
  have hn (t : T) : N t = grow t (B t) := WellFounded.fix_eq _ _ _
  have hprev (t : T) : (B t).val ⊆ (N t).val := by
    rw [hn]
    exact fun _ x => Or.inl (Or.inl x)
  have hN (s t : T) (h : s < t) : (N s).val ⊆ (B t).val :=
    fun _ x => Or.inr (mem_iUnion.mpr ⟨⟨s,h⟩,x⟩)
  let Nall : Set X := ⋃ t, (N t).val
  have hZin : Z ⊆ Nall := by
    intro x hx
    exact mem_iUnion.mpr ⟨Classical.arbitrary T,hprev _ (Or.inl hx)⟩
  have hNcard : #Nall ≤ ℵ₁ := union_size aleph0_lt_aleph_one.le (mk_ord_toType _).le
    (fun t => (Cardinal.mk_le_aleph0_iff.mpr (N t).property.to_subtype).trans aleph0_lt_aleph_one.le)
  have hclosed (x : X) (hx : x ∈ Nall) : L x ⊆ Nall := by
    intro y hy
    obtain ⟨s,hs⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht⟩ := exists_gt (max s (bnd x ⟨y,hy⟩))
    have hxB := hN s t ((le_max_left _ _).trans_lt ht) hs
    refine mem_iUnion.mpr ⟨t,?_⟩
    rw [hn]
    exact Or.inr (mem_iUnion.mpr ⟨⟨x,hxB⟩,⟨hy,(le_max_right _ _).trans_lt ht⟩⟩)
  let C := p ⁻¹' Nall
  have hC : #C ≤ ℵ₁ := (mk_preimage_of_injective p _ hinj).trans hNcard
  obtain ⟨G,hG,hGdom⟩ := bounded_support_family h hm hr ha hb C hC
  let F := ⋃ t, D (B t)
  have hF : #F ≤ Order.succ μ := union_size (aleph0_lt_aleph_one.le.trans
    (hm.le.trans (Order.le_succ _))) ((mk_ord_toType _).trans_le (hm.le.trans (Order.le_succ _)))
      (fun t => hD (B t))
  let w (z : F × G) : Section a := fun i => max (z.1.val i) (z.2.val i)
  have hw : #(range w) ≤ Order.succ μ := mk_range_le.trans (by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' hF hG).trans_eq (mul_eq_self
      (aleph0_lt_aleph_one.le.trans (hm.le.trans (Order.le_succ _)))))
  by_contra hno
  obtain ⟨S,_,hSc,g,hbad⟩ := CountableTailOn.bad hno hw
  let S₀ := S \ C
  have above (y : X) : (Nall ∩ Ioi y).Nonempty := by
    obtain ⟨y',hy'⟩ := exists_gt y
    obtain ⟨x,hx,hx'⟩ := hZ y'
    exact ⟨x,hZin hx,hy'.trans_le hx'⟩
  let proj (y : X) := wellFounded_lt.min _ (above y)
  have hpN (y : X) : proj y ∈ Nall := (wellFounded_lt.min_mem _ (above y)).1
  have hpgt (y : X) : y < proj y := (wellFounded_lt.min_mem _ (above y)).2
  have hpmin {y z : X} (hz : z ∈ Nall) (h : z < proj y) : z ≤ y :=
    le_of_not_gt fun hzy => wellFounded_lt.not_lt_min (Nall ∩ Ioi y) (show z ∈ Nall ∩ Ioi y from ⟨hz,hzy⟩) h
  have outside (i : I) (hi : i ∉ C) : ℵ₁ < Order.cof (Iio (proj (p i))) := by
    by_contra! h
    obtain ⟨z,hz,hpz⟩ := hLco _ h _ (hpgt (p i))
    have hzN := hclosed _ (hpN (p i)) hz
    have heq := hpz.antisymm (hpmin hzN (hLlow _ hz))
    exact hi (show p i ∈ Nall by rw [heq]; exact hzN)
  let A : Set X := (proj ∘ p) '' S₀
  have hScount : S.Countable := countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hSc)
  have hAS : A.Countable := (hScount.mono (show S₀ ⊆ S from fun _ hi => hi.1)).image _
  have hAn : A ⊆ Nall := by rintro _ ⟨y,_,rfl⟩; exact hpN (p y)
  choose t₁ ht₁ using fun x : A => mem_iUnion.mp (hAn x.property)
  obtain ⟨t,ht⟩ := strict_bound isRegular_aleph_one
    ((Cardinal.mk_le_aleph0_iff.mpr hAS.to_subtype).trans_lt aleph0_lt_aleph_one) t₁
  have hAB : A ⊆ (B t).val := fun x hx => hN _ _ (ht ⟨x,hx⟩) (ht₁ ⟨x,hx⟩)
  have hS₀ : S₀ ⊆ labelBands a (e ∘ cut (B t)) (fun x : K (B t) => e x.val) := by
    intro i hi
    have hmem := hAB (mem_image_of_mem (proj ∘ p) hi)
    let x : K (B t) := ⟨proj (p i),hmem,outside i hi.2⟩
    have hcuti : cut (B t) x ∈ Nall := by
      refine mem_iUnion.mpr ⟨t,?_⟩
      rw [hn]
      exact Or.inl (Or.inr (mem_range_self _))
    refine ⟨x,?_,?_⟩
    · change e (cut (B t) x) ≤ a i
      rw [← hpa]
      exact he.monotone (hpmin hcuti (hcut (B t) x))
    · rw [← hpa]
      exact he (hpgt (p i))
  obtain ⟨f,hf,ξ,hξ,hfdom⟩ := hdom (B t) _ hS₀
    ((mk_le_mk_of_subset (show S₀ ⊆ S from fun _ hi => hi.1)).trans hSc) g
  obtain ⟨u,hu,hudom⟩ := hGdom g
  obtain ⟨i,hi,higt,hle⟩ := hbad _ (mem_range_self (f := w)
    (⟨⟨f,mem_iUnion.mpr ⟨t,hf⟩⟩,⟨u,hu⟩⟩)) ξ hξ
  by_cases hic : i ∈ C
  · exact hle.not_gt ((hudom i hic).trans_le (le_max_right _ _))
  · exact hle.not_gt ((hfdom i ⟨hi,hic⟩ higt).trans_le (le_max_left _ _))

end Extraction

private noncomputable def fullLabel (x : Point μ) : Cardinal.{u} :=
  ℵ_ (Ordinal.ToType.mk.symm x).val

private theorem fullLabel_lt (hf : ℵ_ μ.ord = μ) (x : Point μ) : fullLabel x < μ :=
  (aleph_lt_aleph.mpr (Ordinal.ToType.mk.symm x).property).trans_eq hf

private theorem fullLabel_mono : StrictMono (fullLabel (μ := μ)) :=
  fun _ _ h => aleph_lt_aleph.mpr (Ordinal.ToType.mk.symm.strictMono h)

private theorem fullLabel_exists (hf : ℵ_ μ.ord = μ) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκ' : κ < μ) : ∃ x : Point μ, fullLabel x = κ := by
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hκ
  let x := Ordinal.ToType.mk (o := μ.ord) ⟨α,aleph_lt_aleph.mp
    (hα.trans_lt (hκ'.trans_eq hf.symm))⟩
  exact ⟨x,by simpa only [fullLabel,x,OrderIso.symm_apply_apply] using hα⟩

private theorem fullLabel_high {x : Point μ} (hx : ℵ₁ < Order.cof (Iio x)) :
    Order.IsSuccLimit (fullLabel x) ∧ ℵ₁ < (fullLabel x).ord.cof := by
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  let o : Ordinal.{u} := (e x).val
  let ei : Iio x ≃o Iio o :=
    { toFun := fun y => ⟨(e y.val).val, e.strictMono y.property⟩
      invFun := fun y => by
        have hy : y.val < o := y.property
        have ho : o < μ.ord := (e x).property
        let j : Iio μ.ord := ⟨y.val, hy.trans ho⟩
        have hj : j < e x := hy
        refine ⟨e.symm j, ?_⟩
        change e.symm j < x
        simpa only [e.symm_apply_apply] using e.symm.strictMono hj
      left_inv := by
        intro y
        apply Subtype.ext
        exact e.symm_apply_apply y.val
      right_inv := by
        intro y
        apply Subtype.ext
        have hy : y.val < o := y.property
        have ho : o < μ.ord := (e x).property
        let j : Iio μ.ord := ⟨y.val, hy.trans ho⟩
        change (e (e.symm j)).val = j.val
        rw [e.apply_symm_apply]
      map_rel_iff' := by
        intro y z
        exact e.le_iff_le }
  have hx' : ℵ₁ < o.cof := by
    rw [← Ordinal.cof_toType, ← (ei.trans (Ordinal.ToType.mk (o := o))).cof_congr]
    exact hx
  change ℵ₁ < (Ordinal.ToType.mk.symm x).val.cof at hx'
  have hl : Order.IsSuccLimit (Ordinal.ToType.mk.symm x).val :=
    Ordinal.one_lt_cof_iff.mp ((one_lt_aleph0.trans aleph0_lt_aleph_one).trans hx')
  refine ⟨isNormal_aleph.map_isSuccLimit hl,?_⟩
  simpa only [fullLabel,ord_aleph,Ordinal.cof_omega hl] using hx'

/-- The original fixed-point cover. There is no auxiliary square,
power-set, or inner-model hypothesis. -/
theorem ShelahStrong.fixed_point_covers (h : ShelahStrong.{u}) (M : Cardinal.{u}) :
    FixedPointCovers M := by
  classical
  intro μ
  induction μ using Cardinal.lt_wf.induction with
  | ind μ ih =>
    intro hμ hm hc hf
    have hs : μ.IsSingular := ⟨hm.le,(hc.trans_lt hm).ne⟩
    have hω : Order.succ (ℵ₀ : Cardinal.{u}) = ℵ₁ := succ_aleph0
    have hm₁ : ℵ₁ < μ := hω ▸ hs.isSuccLimit.succ_lt hm
    let I := {x : Point μ | (fullLabel x).IsRegular ∧ ℵ₁ < fullLabel x}
    let a (i : I) := fullLabel i.val
    have hr (i : I) : (a i).IsRegular := i.property.1
    have ha (i : I) : ℵ₁ < a i := i.property.2
    have hb (i : I) : a i < μ := fullLabel_lt hf i.val
    have hall (ν) (hν : ν.IsRegular) (hlo : ℵ₁ < ν) (hhi : ν < μ) : ν ∈ range a := by
      obtain ⟨x,hx⟩ := fullLabel_exists hf (aleph0_lt_aleph_one.le.trans hlo.le) hhi
      exact ⟨⟨x,hx.symm ▸ hν,hlo.trans_eq hx.symm⟩,hx⟩
    obtain ⟨i,_⟩ := hall _ (isRegular_succ aleph0_lt_aleph_one.le) (Order.lt_succ ℵ₁)
      (hs.isSuccLimit.succ_lt hm₁)
    letI : Nonempty I := ⟨i⟩
    letI := Cardinal.noMaxOrder hm.le
    have hband (K : Set (Point μ)) (hK : K.Countable)
        (hk : ∀ x ∈ K, ℵ₁ < Order.cof (Iio x)) :
        ∃ b : K → Point μ, (∀ x : K, b x < x.val) ∧
          CountableTailOn a μ (labelBands a (fullLabel ∘ b) (fun x : K => fullLabel x.val)) := by
      obtain ⟨r,hr,hD⟩ := h.high_tail_bands hm₁ (a := a)
        (fun i => i.property.1) ha (Cardinal.mk_le_aleph0_iff.mpr hK.to_subtype)
        (fun x : K => fullLabel x.val) (fun x => ⟨(fullLabel_high (hk _ x.property)).1,
          (fullLabel_high (hk _ x.property)).2,fullLabel_lt hf x.val⟩)
      have b (x : K) : ∃ y : Point μ, fullLabel y = max ℵ₀ (r x) := by
        exact fullLabel_exists hf (le_max_left _ _) ((max_lt
          (aleph0_lt_aleph_one.trans ((fullLabel_high (hk _ x.property)).2.trans_le
            (Ordinal.cof_ord_le _))) (hr x)).trans (fullLabel_lt hf x.val))
      choose b hb using b
      refine ⟨b,fun x => fullLabel_mono.lt_iff_lt.mp ((hb x).trans_lt (max_lt
        (aleph0_lt_aleph_one.trans ((fullLabel_high (hk _ x.property)).2.trans_le
          (Ordinal.cof_ord_le _))) (hr x))),?_⟩
      exact hD.mono fun i ⟨x,hl,hu⟩ => ⟨x,(le_max_right _ _).trans
        ((hb x).symm.trans_le hl),hu⟩
    have hdom := h.splice_high_tail_bands hm₁ hr ha (fun i => (hb i).le)
      ((Ordinal.cof_toType _).trans hc) (p := Subtype.val) Subtype.val_injective
      fullLabel_mono (fun _ => rfl) hband
    have hl (ν : Cardinal.{u}) (hν : ν < μ) (_ : ν.IsSingular)
        (_ : ν.ord.cof ≤ ℵ₀) (hν₁ : Order.succ ℵ₀ < ν) :
        StrictCoverBound (Point ν) ν (Order.succ ℵ₀) 2 (Order.succ ν) := by
      have hprev : FixedPointCovers ν := fun η hη =>
        ih η (hη.trans_lt hν) (hη.trans (hν.le.trans hμ))
      have hcover := h.countable_cover
        ((Order.lt_succ ℵ₀).trans (hν₁.trans_eq (mk_ord_toType _).symm))
        (show FixedPointCovers #(Point ν) by rwa [mk_ord_toType])
      rw [mk_ord_toType] at hcover
      obtain ⟨P,hP,hsize,hcov⟩ := strictCoverBound_succ_iff.mpr hcover
      exact ⟨P,hP,fun C hC => (Order.lt_succ_iff.mp (hsize C hC)).trans_lt
        ((Order.lt_succ ℵ₀).trans hν₁),hcov⟩
    apply (sparse_domination_iff hs hr le_rfl hm (fun i => hω.trans_lt (ha i))
      (fun i => (hb i).le) (fun ν hν hlo hhi => hall _ hν (hω.symm.trans_lt hlo)
        (hhi.lt_of_ne (fun e => hs.not_isRegular (e ▸ hν)))) hl).mp
    obtain ⟨D,hD,hDdom⟩ := (CountableTailOn.univ_iff hb).mp hdom
    exact ⟨D,hD,hω.symm ▸ hDdom⟩

/-- Global single-block covering under Shelah's Strong Hypothesis. -/
theorem ShelahStrong.ssh_single_block {Y : Type u} {κ : Cardinal.{u}}
    (h : ShelahStrong.{u}) (hκ : ℵ₀ ≤ κ) (hY : κ < #Y) :
    CoverBound Y κ κ 2 (Order.succ #Y) :=
  h.single_block_cover hκ hY (h.fixed_point_covers _)

/-- The strict original countable-cofinality statement at every
aleph fixed point, with subsets covered by one set of size `< μ`. -/
theorem ShelahStrong.fixed_point_single_block (h : ShelahStrong.{u})
    (hm : ℵ₀ < μ) (hc : μ.ord.cof = ℵ₀) (hf : ℵ_ μ.ord = μ) :
    StrictCoverBound (Point μ) μ (Order.succ ℵ₀) 2 (Order.succ μ) := by
  obtain ⟨P,hP,hs,hcov⟩ := strictCoverBound_succ_iff.mpr
    (h.fixed_point_covers μ μ le_rfl hm hc hf)
  exact ⟨P,hP,fun C hC => (Order.lt_succ_iff.mp (hs C hC)).trans_lt hm,hcov⟩

/-- The covering number itself is exactly `μ⁺` at these fixed points. -/
theorem ShelahStrong.fixed_point_strict_cov_eq (h : ShelahStrong.{u})
    (hm : ℵ₀ < μ) (hc : μ.ord.cof = ℵ₀) (hf : ℵ_ μ.ord = μ) :
    strictCov (Point μ) μ (Order.succ ℵ₀) 2 = Order.succ μ := by
  have hs : μ.IsSingular := ⟨hm.le,(hc.trans_lt hm).ne⟩
  have ht : Order.succ (ℵ₀ : Cardinal.{u}) ≤ μ := Order.succ_le_iff.mpr hm
  have hlo : (2 : Cardinal.{u}) ≤ μ.ord.cof :=
    (show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans_eq hc.symm
  have hhi : μ.ord.cof < Order.succ (ℵ₀ : Cardinal.{u}) :=
    hc.trans_lt (Order.lt_succ _)
  exact le_antisymm ((strictCov_spec ht one_lt_two).2 (h.fixed_point_single_block hm hc hf))
    ((GammaRepresentable.succ hs hlo hhi).le_pp.trans
      (pp_le_strictCov (mk_ord_toType _) ht one_lt_two))

/-- The usual cofinality formula for the inclusion poset of small subsets. -/
theorem ShelahStrong.ssh_inclusion_cof {Y : Type u} {κ : Cardinal.{u}}
    (h : ShelahStrong.{u}) (hκ : ℵ₀ ≤ κ) (hY : κ < #Y) :
    Order.cof (FixedSets Y κ) = if (#Y).ord.cof ≤ κ then Order.succ #Y else #Y :=
  h.inclusion_cof hκ hY (h.fixed_point_covers _)

end InfinitaryCombinatorics.PCF
