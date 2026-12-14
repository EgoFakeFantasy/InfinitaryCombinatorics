import InfinitaryCombinatorics.PCF.SingularScales
import InfinitaryCombinatorics.PCF.GammaRows

/-!
# Representations modulo the bounded ideal

Eisworth, *The Pseudopower Dichotomy*, Corollary 3.2.3 (Shelah).
Finite uniform rows yield one column that retains the full spectral
maximum on all large subselections. Thin that column to an increasing
sequence and identify the exact threshold ideal with the bounded
ideal. In particular this does not replace the ideal by an arbitrary
complete extension.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X R Y : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {κ μ θ τ : Cardinal.{u}}

/-- Positivity at a maximum is witnessed by an ultrafilter at the
maximum on this very support. -/
theorem onSupport_top_iff (hr : ∀ i, (a i).IsRegular)
    (hm : ∀ ν, Possible a ν → ν ≤ τ) (S : Set I) :
    OnSupport a S τ ↔ ¬ (belowIdeal a τ).Small S := by
  constructor
  · rintro ⟨U,hu,hn,ht⟩ hs
    exact hn (positive_threshold a hu ht le_rfl S hs)
  intro hs
  by_contra hn
  apply hs
  intro U hu hU
  obtain ⟨ν,hν,h⟩ := ultra_tcf_indexed hr hu
  refine (cofBelow_iff a h _).mpr ((hm ν ⟨hν,U,hu,h⟩).lt_of_ne ?_)
  rintro rfl
  exact hn ⟨U,hu,hU,h⟩

/-- Taking an image transports the entire spectrum of the support
when the index set is progressive for the labels. The map need not
be injective. -/
theorem onSupport_image_iff (g : I → X) (hr : ∀ x, (b x).IsRegular)
    (hp : ∀ x, #I < b x) (S : Set I) :
    OnSupport b (g '' S) τ ↔ OnSupport (b ∘ g) S τ := by
  rw [← possible_restrict_iff hr,← possible_restrict_iff (a := b ∘ g) (fun i => hr (g i))]
  constructor
  · intro h
    refine possible_of_possible (fun i : S => hr (g i.val))
      (fun i => (mk_image_le.trans (mk_set_le S)).trans_lt (hp (g i.val))) ?_ h
    rintro ⟨_,i,hi,rfl⟩
    exact possible_coordinate _ (fun j : S => hr (g j.val)) ⟨i,hi⟩
  intro h
  exact possible_of_possible (fun x : g '' S => hr x.val)
    (fun x => (mk_set_le S).trans_lt (hp x.val))
    (fun i : S => possible_coordinate _ (fun x : g '' S => hr x.val)
      ⟨g i.val,mem_image_of_mem g i.property⟩) h

/-- The column selection argument for finite rows. The output remains
positive for every large subset, not just the first selected one. -/
theorem finite_positive_column (J : Ideal X) (hR : κ ≤ #R)
    (hY : #Y < ℵ₀) (d : Y → R → X)
    (h : ∀ U : Set R, κ ≤ #U → ¬ J.Small (⋃ y, d y '' U : Set X)) :
    ∃ (y : Y) (U : Set R), κ ≤ #U ∧
      ∀ V : Set R, V ⊆ U → κ ≤ #V → ¬ J.Small (d y '' V : Set X) := by
  classical
  letI := mk_lt_aleph0_iff.mp hY
  letI := Fintype.ofFinite Y
  by_contra! hn
  have shrink (s : Finset Y) : ∃ U : Set R, κ ≤ #U ∧
      ∀ y ∈ s, J.Small (d y '' U : Set X) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨univ,hR.trans_eq mk_univ.symm,by simp⟩
    | @insert y s _ ih =>
      obtain ⟨U,hU,hs⟩ := ih
      obtain ⟨V,hv,hV,hy⟩ := hn y U hU
      refine ⟨V,hV,fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      exact J.subset_small (hs z hz) (fun _ ha => image_mono hv ha)
  obtain ⟨U,hU,hs⟩ := shrink Finset.univ
  exact h U hU (complete_aleph0 J hY (fun y => d y '' U) (fun y => hs y (Finset.mem_univ y)))

/-- Select a column with full maximum on every large subset of
the retained rows. -/
theorem GammaRows.column {L : R → Set X} {w : Cardinal.{u}}
    (h : GammaRows μ θ ℵ₀ ℵ₀ τ b L) (hw : w < ℵ₀) (he : ∀ r, #(L r) = w) :
    ∃ (U : Set R) (d : U → X), μ.ord.cof ≤ #U ∧
      (∀ r, d r ∈ L r.val) ∧
      ∀ V : Set U, μ.ord.cof ≤ #V → OnSupport b (d '' V) τ := by
  classical
  let e (r) : Point w ≃ L r := Classical.choice (Cardinal.eq.mp
    ((mk_ord_toType w).trans (he r).symm))
  let d (y : Point w) (r : R) := (e r y).val
  have eq (U : Set R) : (⋃ y, d y '' U) = rowUnion L U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,r,hr,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨r,hr,(e r y).property⟩
    intro hx
    obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy⟩ := (e r).surjective ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨y,r,hr,congrArg Subtype.val hy⟩
  have top := onSupport_top_iff h.regular (τ := τ) (fun _ hp => h.top.2 hp)
  have hf (U : Set R) (hu : μ.ord.cof ≤ #U) :
      ¬ (belowIdeal b τ).Small (⋃ y, d y '' U : Set X) := by
    rw [eq U]
    exact (top _).mp ((completeOn_aleph0_iff h.regular).mp (h.full U hu))
  obtain ⟨y,U,hu,hy⟩ := finite_positive_column _ h.rows.ge
    ((mk_ord_toType w).trans_lt hw) d hf
  refine ⟨U,fun r => d y r.val,hu,fun r => (e r.val y).property,fun V hv => ?_⟩
  have hm := hy (Subtype.val '' V) (by rintro _ ⟨r,_,rfl⟩; exact r.property)
    (hv.trans_eq (mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn).symm)
  rw [image_image] at hm
  exact (top _).mpr hm

/-- On a regular initial ordinal, obtaining the maximum precisely on
large supports identifies the entire threshold ideal. -/
theorem belowIdeal_eq_tail {c : Point κ → Cardinal.{u}} (hk : κ.IsRegular)
    (hr : ∀ i, (c i).IsRegular) (hm : ∀ ν, Possible c ν → ν ≤ τ)
    (h : ∀ S, OnSupport c S τ ↔ κ ≤ #S) :
    belowIdeal c τ = SetIdeal.ofFilter Filter.atTop := by
  letI := point_nonempty hk
  apply Ideal.ext
  intro P
  let S : Set (Point κ) := {i | P i}
  have hs := (onSupport_top_iff hr hm S).symm.trans (h S)
  constructor
  · intro hp
    have hl : #S < κ := lt_of_not_ge fun he => (hs.mpr he) hp
    obtain ⟨i,hi⟩ := strict_bound hk hl (Subtype.val : S → Point κ)
    exact Filter.mem_atTop_sets.mpr ⟨i,fun j hj hP => (hi ⟨j,hP⟩).not_ge hj⟩
  intro hp
  obtain ⟨i,hi⟩ := Filter.mem_atTop_sets.mp hp
  by_contra hn
  have sub : S ⊆ Iio i := fun j hj => lt_of_not_ge fun hji => hi j hji hj
  exact (hs.mp hn).not_gt ((mk_le_mk_of_subset sub).trans_lt (initial_small i))

/-- The form of a representation on a strictly increasing sequence
that records the *exact* bounded ideal, not only an extension of it. -/
structure BoundedRepresentation (μ τ : Cardinal.{u})
    (c : Point μ.ord.cof → Cardinal.{u}) : Prop where
  increasing : StrictMono c
  factors : Factors c μ
  high : ∀ i, μ.ord.cof < c i
  top : IsGreatest {ν | Possible c ν} τ
  threshold : belowIdeal c τ = SetIdeal.ofFilter Filter.atTop
  scale : Nonempty (TailScale c (Point τ))

theorem GammaRows.bounded_sequence {L : R → Set X} {w : Cardinal.{u}}
    (h : GammaRows μ θ ℵ₀ ℵ₀ τ b L) (hm : μ.IsSingular)
    (ht : μ ≤ τ) (hle : μ.ord.cof ≤ θ) (hw : w < ℵ₀) (he : ∀ r, #(L r) = w) :
    ∃ c, BoundedRepresentation μ τ c := by
  obtain ⟨U,d,hu,_,hd⟩ := h.column hw he
  have hn (ρ) (hρ : ρ < μ) : ∃ r, ρ < (b ∘ d) r := by
    by_contra! h'
    have ha := hd univ (hu.trans_eq mk_univ.symm)
    exact ht.not_gt (h.bounded _ ⟨ρ,hρ,by rintro _ ⟨r,_,rfl⟩; exact h' r⟩ τ
      ((completeOn_aleph0_iff h.regular).mpr ha))
  obtain ⟨e,hs,ha,hg⟩ := singular_sequence hm
    (b := b ∘ d) (fun _ => h.regular _) (fun _ => h.low _) hn
  let g := d ∘ e
  let c := b ∘ g
  have hp (x) : #(Point μ.ord.cof) < b x :=
    (mk_ord_toType _).trans_lt (hle.trans_lt (h.high x))
  have hmax (ν) (hv : Possible c ν) : ν ≤ τ :=
    h.top.2 (possible_of_possible h.regular hp (fun i => possible_coordinate b h.regular (g i)) hv)
  have hspec (S : Set (Point μ.ord.cof)) : OnSupport c S τ ↔ μ.ord.cof ≤ #S := by
    rw [show c = b ∘ g from rfl,← onSupport_image_iff g h.regular hp]
    constructor
    · intro hS
      by_contra! hl
      let f (r : S) := c r.val
      apply ht.not_gt
      apply h.bounded (g '' S) _ τ ((completeOn_aleph0_iff h.regular).mpr hS)
      refine ⟨⨆ r, f r,iSup_lt_of_lt_cof_ord hl (fun _ => ha.below _),?_⟩
      rintro _ ⟨r,hr,rfl⟩
      exact le_ciSup (f := f) ⟨μ,forall_mem_range.mpr fun _ => (ha.below _).le⟩ ⟨r,hr⟩
    intro hS
    have hi : Function.Injective e := Function.Injective.of_comp hs.injective
    have hl := hd (e '' S) (hS.trans_eq (mk_image_eq_of_injOn _ _ hi.injOn).symm)
    rwa [image_image] at hl
  have hk := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  have top : IsGreatest {ν | Possible c ν} τ := by
    obtain ⟨V,hv,_,htcf⟩ := (hspec univ).mpr
      ((mk_ord_toType _).ge.trans_eq mk_univ.symm)
    exact ⟨⟨h.top.1.1,V,hv,htcf⟩,fun {_} => hmax _⟩
  have eq := belowIdeal_eq_tail hk ha.regular hmax hspec
  letI := point_nonempty hk
  refine ⟨c,hs,ha,hg,top,eq,?_⟩
  exact (tailScale_iff_threshold ha.regular (fun i => hp (g i)) top).mpr
    (by rw [eq]; exact fun _ h' => h')

/-- For increasing labels tending to μ, boundedness in the labels
and boundedness in the index order give the very same ideal. -/
theorem Factors.boundedTags_eq_tail [LinearOrder I] [Nonempty I]
    (h : Factors a μ) (ha : Monotone a) (hμ : 0 < μ) :
    boundedTags a hμ = SetIdeal.ofFilter Filter.atTop := by
  apply Ideal.ext
  intro P
  constructor
  · rintro ⟨ρ,hρ,hP⟩
    obtain ⟨i,hi⟩ := h.tend ρ hρ
    exact Filter.mem_atTop_sets.mpr ⟨i,fun j hj hp => (hi j hj).not_ge (hP _ hp)⟩
  intro hP
  obtain ⟨i,hi⟩ := Filter.mem_atTop_sets.mp hP
  exact ⟨a i,h.below i,fun j hj => ha (le_of_not_ge (fun hji => hi j hji hj))⟩

theorem BoundedRepresentation.gamma {c : Point μ.ord.cof → Cardinal.{u}}
    (h : BoundedRepresentation μ τ c) (hm : μ.IsSingular) :
    GammaRepresentable μ (Order.succ μ.ord.cof) μ.ord.cof τ := by
  letI := point_nonempty (isRegular_cof (isSuccLimit_ord hm.aleph0_le))
  have hi := (mk_ord_toType μ.ord.cof).trans_lt hm.cof_ord_lt
  have ht : τ.IsRegular := h.top.1.1
  have h0 := aleph0_pos.trans_le hm.aleph0_le
  have hj := h.factors.boundedTags_proper h0
  have hJ : SetIdeal.CompleteBelow (boundedTags c h0) μ.ord.cof := boundedTags_complete h0 le_rfl
  rw [h.factors.boundedTags_eq_tail h.increasing.monotone h0] at hj hJ
  have hc := (tailScale_iff_tcf h.factors.regular ht).mp h.scale
  have he (i : Point μ.ord.cof) : (SetIdeal.ofFilter Filter.atTop).Eventually (fun j => i ≤ j) :=
    tail_eventually_iff.mpr ⟨i,fun _ hi => hi⟩
  refine ⟨hm,h.factors.tail_lower hi hj he hc,ht,_,c,_,(mk_ord_toType _).trans_lt
    (Order.lt_succ _),h.increasing.injective,h.factors.regular,
    fun i => (mk_ord_toType _).trans_lt (h.high i),h.factors.below,hj,hJ,?_,hc,h.top⟩
  exact fun ρ hρ => tail_eventually_iff.mpr (h.factors.tend ρ hρ)

/-- Eisworth 3.2.3 with the original inclusive parameter θ and
eventual closure stated directly in terms of pp at smaller bases.
Only cf μ (not θ) needs to be regular and uncountable. -/
theorem Represented.by_bounded (h : Represented μ θ τ) (hm : μ.IsSingular)
    (hω : ℵ₀ < μ.ord.cof) (hle : μ.ord.cof ≤ θ) (hθ : θ < μ)
    (hc : ∃ ξ < μ, ∀ ν, ξ < ν → ν < μ → ν.IsSingular → ν.ord.cof ≤ θ → ppAt ν θ < μ) :
    ∃ c, BoundedRepresentation μ τ c := by
  obtain ⟨ξ,hξ,hc⟩ := hc
  have he : EventuallyGammaClosed μ (Order.succ θ) ℵ₀ := by
    refine ⟨max ξ θ,max_lt hξ hθ,fun ν hν hl hs _ ht => ?_⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hν
    rw [ppGammaStrict_aleph0 hs h₂]
    exact hc ν h₁ hl hs (Order.lt_succ_iff.mp ht)
  have hg := (gammaRepresentable_aleph0_iff hm hθ).mpr h
  obtain ⟨R,X,b,L,w,hw,hb,hs⟩ := hg.organized_uniform
    (hm.isSuccLimit.succ_lt hθ) (isRegular_succ (hω.le.trans hle)) isRegular_aleph0 hω he
  exact hb.bounded_sequence hm hg.2.1.le (hle.trans (Order.le_succ _)) hw hs

/-- At an eventually closed base of uncountable cofinality, bounded
representations capture the full spectrum, not just its supremum. -/
theorem represented_iff_bounded (hm : μ.IsSingular)
    (hω : ℵ₀ < μ.ord.cof) (hle : μ.ord.cof ≤ θ) (hθ : θ < μ)
    (hc : ∃ ξ < μ, ∀ ν, ξ < ν → ν < μ → ν.IsSingular → ν.ord.cof ≤ θ → ppAt ν θ < μ) :
    Represented μ θ τ ↔ ∃ c, BoundedRepresentation μ τ c :=
  ⟨fun h => h.by_bounded hm hω hle hθ hc,fun ⟨_,H⟩ =>
    (gammaRepresentable_aleph0_iff hm hθ).mp
      ((H.gamma hm).mono (Order.succ_le_succ hle) hω.le)⟩

end InfinitaryCombinatorics.PCF
