import InfinitaryCombinatorics.PCF.GammaReduction

/-!
# Organized rows for complete representations

Eisworth, *The Pseudopower Dichotomy*, Lemma 3.2.2. Rows can overlap.
We first give a formulation with individual widths <σ and then thin to
a common width when σ < cf μ. A full-size set of rows means a set of
cardinality cf μ, equivalently an unbounded subset after enumeration
by the initial ordinal of cf μ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X R Y : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ θ σ ρ τ κ ξ : Cardinal.{u}}

/-- Some fibre retains the whole regular cardinal. -/
theorem large_fiber (hr : κ.IsRegular) (hX : κ ≤ #X) (hY : #Y < κ) (p : X → Y) :
    ∃ y, κ ≤ #{x | p x = y} := by
  by_contra! h
  have hu : (univ : Set X) ⊆ ⋃ y, {x | p x = y} :=
    fun x _ => mem_iUnion.mpr ⟨p x,rfl⟩
  exact (hX.trans_eq mk_univ.symm).not_gt
    ((mk_le_mk_of_subset hu).trans_lt (mk_iUnion_le_sum_mk.trans_lt
      (sum_lt_of_isRegular hr hY h)))

/-- A bounded cover for which *any* cf μ many pieces still cover. -/
theorem singular_tail_cover (hm : μ.IsSingular) (hb : ∀ i, a i < μ) :
    ∃ S : Point μ.ord.cof → Set I,
      (∀ r, ∃ L < μ, ∀ i ∈ S r, a i ≤ L) ∧
      ∀ U : Set (Point μ.ord.cof), μ.ord.cof ≤ #U → ∀ i, ∃ r ∈ U, i ∈ S r := by
  obtain ⟨R,c,hR,hc,_⟩ := singular_factors hm
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType μ.ord.cof).trans hR.symm)
  let S (r : Point μ.ord.cof) := {i | ∃ s < r, a i < c (e s)}
  refine ⟨S,?_,?_⟩
  · intro r
    let f (s : Iio r) := c (e s.val)
    refine ⟨⨆ s, f s,iSup_lt_of_lt_cof_ord (initial_small r) (fun s => hc.below _),?_⟩
    rintro i ⟨s,hs,hi⟩
    exact hi.le.trans (le_ciSup (f := f)
      ⟨μ,forall_mem_range.mpr fun s => (hc.below _).le⟩ ⟨s,hs⟩)
  intro U hU i
  obtain ⟨r,hr⟩ := hc.tend _ (hb i)
  obtain ⟨s,rfl⟩ := e.surjective r
  have hκ := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  obtain ⟨t,ht⟩ := strict_bound hκ
    ((mk_ord_toType 1).trans_lt (one_lt_aleph0.trans_le hκ.aleph0_le))
    (fun _ : Point 1 => s)
  have hs := ht (Ordinal.ToType.mk ⟨0,by simp⟩)
  have hn : ¬U ⊆ Iio t := fun hu =>
    hU.not_gt ((mk_le_mk_of_subset hu).trans_lt (initial_small _))
  obtain ⟨u,hu,hut⟩ := not_subset.mp hn
  exact ⟨u,hu,s,hs.trans_le (le_of_not_gt hut),hr _ le_rfl⟩

/-- Union of the rows indexed by U. -/
def rowUnion (L : R → Set X) (U : Set R) : Set X := ⋃ r ∈ U, L r

/-- The row labels enumerate a set, not a multiset. Every full-size
selection captures τ with the original completeness ρ; below μ the local
exclusion is stated for σ, possibly smaller. -/
structure GammaRows (μ θ σ ρ τ : Cardinal.{u}) (b : X → Cardinal.{u}) (L : R → Set X) :
    Prop where
  rows : #R = μ.ord.cof
  size : #X ≤ μ.ord.cof
  inj : Function.Injective b
  regular : ∀ x, (b x).IsRegular
  high : ∀ x, θ < b x
  low : ∀ x, b x < μ
  width : ∀ r, #(L r) < σ
  bounded : ∀ T : Set X, (∃ ν < μ, ∀ x ∈ T, b x ≤ ν) →
    ∀ ζ, CompleteOn b T σ ζ → ζ < μ
  top : IsGreatest {ζ | Possible b ζ} τ
  full : ∀ U : Set R, μ.ord.cof ≤ #U → CompleteOn b (rowUnion L U) ρ τ

variable {L : R → Set X}

/-- In particular, taking any fewer than cf μ rows forces every
σ-complete cofinality below μ. -/
theorem GammaRows.small (h : GammaRows μ θ σ ρ τ b L) (hm : μ.IsSingular)
    (hs : σ ≤ μ.ord.cof) (U : Set R) (hU : #U < μ.ord.cof) :
    ∀ ζ, CompleteOn b (rowUnion L U) σ ζ → ζ < μ := by
  have hκ := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  have hx : #(rowUnion L U) < μ.ord.cof := by
    have he : rowUnion L U = ⋃ r : U, L r.val := by
      ext x
      exact ⟨fun hx => by
        obtain ⟨r,hr,hl⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion.mpr ⟨⟨r,hr⟩,hl⟩,fun hx => by
        obtain ⟨r,hr⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨r.val,r.property,hr⟩⟩
    rw [he]
    exact mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hκ hU
      (fun r => (h.width r.val).trans_le hs))
  let f (x : rowUnion L U) := b x.val
  apply h.bounded
  exact ⟨⨆ x, f x,iSup_lt_of_lt_cof_ord hx (fun x => h.low _),fun x hx' =>
    le_ciSup (f := f) ⟨μ,forall_mem_range.mpr fun _ => (h.low _).le⟩ ⟨x,hx'⟩⟩

/-- On the labels in any full-size selection, both the complete
cofinality and the ordinary maximum are τ. -/
theorem GammaRows.full_spec (h : GammaRows μ θ σ ρ τ b L)
    (U : Set R) (hu : μ.ord.cof ≤ #U) :
    let d := fun x : rowUnion L U => b x.val
    CompletePossible d ρ τ ∧ IsGreatest {ζ | Possible d ζ} τ := by
  have ha := (completePossible_restrict_iff h.regular _).mpr (h.full U hu)
  refine ⟨ha,ha.possible (fun i => h.regular i.val),?_⟩
  intro ζ hz
  obtain ⟨J,hJ,_,hT⟩ := (possible_restrict_iff h.regular _).mp hz
  exact h.top.2 ⟨hz.1,J,hJ,hT⟩

/-- Thin the rows to one fixed width. Here the strict inequality
σ < cf μ is what makes the pigeonhole step work. -/
theorem GammaRows.uniform (h : GammaRows μ θ σ ρ τ b L)
    (hm : μ.IsSingular) (hs : σ < μ.ord.cof) :
    ∃ (U : Set R) (w : Cardinal.{u}), w < σ ∧
      GammaRows μ θ σ ρ τ b (fun r : U => L r.val) ∧ ∀ r : U, #(L r.val) = w := by
  let p (r : R) : Point σ := Ordinal.ToType.mk ⟨(#(L r)).ord,ord_lt_ord.mpr (h.width r)⟩
  have hκ := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  obtain ⟨z,hz⟩ := large_fiber hκ h.rows.ge ((mk_ord_toType σ).trans_lt hs) p
  let U := {r | p r = z}
  have hU : #U = μ.ord.cof := le_antisymm ((mk_set_le U).trans_eq h.rows) hz
  let w := (Ordinal.ToType.mk.symm z).val.card
  refine ⟨U,w,lt_ord.mp (Ordinal.ToType.mk.symm z).property,
    ⟨hU,h.size,h.inj,h.regular,h.high,h.low,fun r => h.width r.val,h.bounded,h.top,?_⟩,?_⟩
  · intro V hV
    have hv := h.full (Subtype.val '' V) (hV.trans_eq
      (mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn).symm)
    apply hv.mono
    intro x hx
    obtain ⟨_,⟨r,hr,rfl⟩,hx'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨r,hr,hx'⟩
  · intro r
    have e : p r.val = z := r.property
    simp only [w,← e,p,OrderIso.symm_apply_apply,card_ord]

private theorem row_size (hs : σ ≤ κ) (hk : ℵ₀ ≤ κ) (hr : #R ≤ κ)
    (hl : ∀ r, #(L r) < σ) (U : Set R) : #(rowUnion L U) ≤ κ := by
  have sub : rowUnion L U ⊆ ⋃ r, L r := iUnion₂_subset fun r _ => subset_iUnion L r
  exact (mk_le_mk_of_subset sub).trans (union_size hk hr fun r => (hl r).le.trans hs)

/-- Produce rows on a common injective family of high regulars.
This variable-width version only needs σ ≤ cf μ. -/
theorem GammaRepresentable.organized (h : GammaRepresentable μ θ ρ τ)
    (hθ : θ < μ) (hrθ : θ.IsRegular) (hs : σ.IsRegular)
    (hle : σ ≤ μ.ord.cof) (hc : EventuallyGammaClosed μ θ σ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}) (L : Point μ.ord.cof → Set X),
      GammaRows μ θ σ ρ τ b L := by
  classical
  obtain ⟨ξ,hξ,hg⟩ := hc.cut h.1 hθ hrθ
  obtain ⟨I,a,hi,_,hr,hmin,hmax,ht,hm⟩ := h.tail_product hg.1
  obtain ⟨S,hS,hcov⟩ := singular_tail_cover h.1 hmax
  let R := Point μ.ord.cof
  have hR : #R = μ.ord.cof := mk_ord_toType _
  have hco := h.cof_bounds.2
  have hcω := hs.aleph0_le.trans hle
  let δ := Order.succ θ
  have hd : δ.IsRegular := isRegular_succ hrθ.aleph0_le
  have hu : ℵ₁ < δ := (aleph_one_le_iff.mpr (hcω.trans_lt hco)).trans_lt (Order.lt_succ _)
  obtain ⟨X,b,L,hb,hL,hsim⟩ := simultaneous_size_reduction hr hs ht (fun _ hv => hm.2 hv)
    S hd hu (hi.trans (Order.lt_succ _))
    (fun i => (Order.succ_le_iff.mpr hξ).trans_lt (hmin i))
    (hle.trans_eq hR.symm) (hR.trans_lt (hco.trans (Order.lt_succ _)))
  have hsize (U : Set R) := row_size hle hcω hR.le (fun r => (hL r).1) U
  let T := rowUnion L univ
  let d (x : T) := b x.val
  have hd' (x : T) : (d x).IsRegular := (hb x.val).1
  have bounds (x : T) : ξ < d x ∧ d x < μ := by
    obtain ⟨r,_,hx⟩ := mem_iUnion₂.mp x.property
    exact hg.local_bounds hξ.le hi hr (fun i _ => hmin i) (hS r) ((hL r).2 x.val hx)
  have ht' : #T ≤ μ.ord.cof := hsize _
  have hpc : CompletePossible d ρ τ := (hsim univ (hcov _ (hR.ge.trans_eq mk_univ.symm))).1
  obtain ⟨Y,c,hy,hin,he,hw⟩ := hpc.distinct hd' (fun x =>
    ht'.trans_lt (hco.trans (hξ.trans (bounds x).1)))
  have hy' := hy.trans ht'
  have hc' (y : Y) : (c y).IsRegular ∧ ξ < c y ∧ c y < μ ∧ Possible a (c y) := by
    obtain ⟨x,hx⟩ := show c y ∈ range d from he ▸ mem_range_self y
    exact hx ▸ ⟨hd' x,(bounds x).1,(bounds x).2,hb x.val⟩
  choose p hp using fun x : T => show d x ∈ range c from he ▸ mem_range_self x
  let q (r : R) (x : L r) : Y := p ⟨x.val,mem_iUnion₂.mpr ⟨r,mem_univ _,x.property⟩⟩
  let V (r : R) := range (q r)
  have hreg (y : Y) := (hc' y).1
  have hmin' (y : Y) := hξ.trans (hc' y).2.1
  refine ⟨Y,c,V,hR,hy',hin,hreg,hmin',fun y => (hc' y).2.2.1,
    fun r => mk_range_le.trans_lt (hL r).1,?_,
    ⟨hw.possible hreg,fun _ hz => hm.2 (possible_of_possible hr
      (fun i => hy'.trans_lt (hco.trans (hξ.trans (hmin i)))) (fun y => (hc' y).2.2.2) hz)⟩,?_⟩
  · intro A hu ζ hz
    exact hg.completeOn_lt hξ.le (hy'.trans_lt hco) hreg (fun y _ => (hc' y).2.1) hu hz
  intro U hU
  have sub : rowUnion L U ⊆ T := iUnion₂_subset fun r _ =>
    subset_iUnion₂_of_subset r (mem_univ _) Subset.rfl
  have hp' (x : rowUnion L U) : p ⟨x.val,sub x.property⟩ ∈ rowUnion V U := by
    obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp x.property
    exact mem_iUnion₂.mpr ⟨r,hr,⟨x.val,hx⟩,rfl⟩
  let j (x : rowUnion L U) : rowUnion V U := ⟨p ⟨x.val,sub x.property⟩,hp' x⟩
  apply (completePossible_restrict_iff hreg _).mp
  apply (hsim U (hcov U hU)).1.map j
    (fun x => (hp ⟨x.val,sub x.property⟩).symm) (fun y => hreg y.val)
  exact fun y => (mk_subtype_le _).trans_lt ((hsize U).trans_lt (hco.trans (hmin' _)))

/-- Eisworth 3.2.2 with the strict inequality used in the uniform-width
step. In particular no countable union is substituted for a finite
row at σ = ℵ₀. -/
theorem GammaRepresentable.organized_uniform (h : GammaRepresentable μ θ ρ τ)
    (hθ : θ < μ) (hrθ : θ.IsRegular) (hs : σ.IsRegular)
    (hle : σ < μ.ord.cof) (hc : EventuallyGammaClosed μ θ σ) :
    ∃ (R X : Type u) (b : X → Cardinal.{u}) (L : R → Set X) (w : Cardinal.{u}),
      w < σ ∧ GammaRows μ θ σ ρ τ b L ∧ ∀ r, #(L r) = w := by
  obtain ⟨X,b,L,hL⟩ := h.organized hθ hrθ hs hle.le hc
  obtain ⟨U,w,hw,hu,he⟩ := hL.uniform h.1 hle
  exact ⟨U,X,b,_,w,hw,hu,he⟩

end InfinitaryCombinatorics.PCF
