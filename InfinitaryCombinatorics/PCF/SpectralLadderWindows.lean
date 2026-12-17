import InfinitaryCombinatorics.PCF.SpectralLadderNormalization
import InfinitaryCombinatorics.PCF.RowCut
import InfinitaryCombinatorics.Principles.ClubGuessing

/-!
# Repeated small supports below a stationary set of cuts

Use the full cofinality of a cut to normalize a ladder, and press down
only on a proper initial segment of the resulting blocks. If there is no
high true cofinality on the original labels modulo bounded sets, the prices
of these small blocks are cofinal in the original limit inside one bounded
window. This is a conditional alternative, not a nesting theorem.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A : Type u} {c : A → Cardinal.{u}} {θ τ L : Cardinal.{u}}
    {x : Point τ → Cardinal.{u}}

/-- Enumerate a cofinal ladder without moving down past the prescribed start. -/
private theorem ladder_above {α δ : Point τ} (hl : α < δ) (hd : Order.cof (Iio δ) = θ) :
    ∃ p : Point θ → Point τ, StrictMono p ∧ (∀ i, α ≤ p i ∧ p i < δ) ∧
      ∀ j < δ, ∃ i, j ≤ p i := by
  let H := {i : Iio δ | α ≤ i.val}
  have hco : IsCofinal (range (Subtype.val : H → Iio δ)) := by
    intro i
    let j : Iio δ := ⟨max α i.val,max_lt hl i.property⟩
    exact ⟨j,⟨⟨j,le_max_left α i.val⟩,rfl⟩,le_max_right α i.val⟩
  obtain ⟨T,hT,ht⟩ := Ordinal.exists_ord_cof_eq H
  rw [Order.cof_congr_of_strictMono (Subtype.strictMono_coe (· ∈ H)) hco,hd] at ht
  let e : T ≃o Point θ :=
    OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (ht.trans (Ordinal.type_toType _).symm)).some
  refine ⟨fun i => (e.symm i).val.val.val,fun _ _ h => e.symm.strictMono h,
    fun i => ⟨(e.symm i).val.property,(e.symm i).val.val.property⟩,?_⟩
  intro j hj
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := hco ⟨j,hj⟩
  obtain ⟨z,hz,hkz⟩ := hT k
  refine ⟨e ⟨z,hz⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact le_trans hk (show k.val ≤ z.val from hkz)

/-- The limiting cardinal in the factors interface is the supremum of
the actual labels, not a bound from the ambient spectrum. -/
theorem factors_of_strictMono {a : Point θ → Cardinal.{u}} (hθ : θ.IsRegular)
    (hr : ∀ i, (a i).IsRegular) (ha : StrictMono a) : Factors a (sSup (range a)) := by
  have : Nonempty (Point θ) := point_nonempty hθ
  have hb := Cardinal.bddAbove_of_small (s := range a)
  have : NoMaxOrder (Point θ) := Cardinal.noMaxOrder hθ.aleph0_le
  refine ⟨hr,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := exists_gt i
    exact (ha hj).trans_le (le_csSup hb (mem_range_self j))
  intro μ hμ
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (lt_csSup_iff hb (range_nonempty _)).mp hμ
  exact ⟨i,fun j hj => hi.trans_le (ha.monotone hj)⟩

/-- A cut with a full cofinal ladder and a bounded prefix of its *blocks*.
The ordinal β is strictly below θ. The entire ladder need not be bounded by γ.
All supports live on the actual index set, even when the ambient x is too long
to be progressive. -/
structure LadderWindow (x : Point τ → Cardinal.{u}) (d : Point θ → Point τ)
    (κ η : Cardinal.{u}) (α γ δ : Point τ) (β : Point θ) : Prop where
  mono : StrictMono d
  range_sub : range d ⊆ Ico α δ
  cofinal : ∀ j < δ, ∃ i, j ≤ d i
  above : sSup (x '' Iio δ) < η
  tcf : HasTrueCofinality (frame (x ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η)
  maximum : IsGreatest {ρ | OnSupport x (range d) ρ} η
  blocks : ∃ V : Iio β → Set (Point τ),
    (∀ i, V i ⊆ range d ∩ Ico α γ ∧ (V i).Infinite ∧ #(V i) ≤ κ ∧
      IsGreatest {ρ | OnSupport x (V i) ρ} η) ∧
    ∀ ⦃i j⦄, i < j → ∀ u ∈ V i, ∀ v ∈ V j, u < v

/-- Push a greatest reading back to the ambient family using only local
progressivity. Neither a global bound by the ambient size nor full-spectrum
progressivity is assumed. -/
theorem greatest_onSupport_image {I X : Type u} {b : X → Cardinal.{u}}
    {η : Cardinal.{u}} {p : I → X} {T : Set I}
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i ∈ T, #T < b (p i))
    (hm : IsGreatest {ρ | OnSupport (b ∘ p) T ρ} η) :
    IsGreatest {ρ | OnSupport b (p '' T) ρ} η := by
  have he (ρ) := onSupport_image_local (τ := ρ) p hr T hp
  exact ⟨(he _).mpr hm.1, fun _ h => hm.2 ((he _).mp h)⟩

/-- At any cut of cofinality θ, localize the maximum of one normalized ladder
below a regressive bound, with β successive small witnesses. -/
theorem ladder_window_at_cut (hθ : θ.IsRegular) (hA : #A < θ)
    (hr : ∀ i, (c i).IsRegular) (hp : ∀ i, #A < c i)
    (hx : StrictMono x) (ha : ∀ i, Possible c (x i)) (hi : ∀ i, θ < x i)
    {α δ : Point τ} (hl : α < δ) (hd : Order.cof (Iio δ) = θ) (β : Point θ) :
    ∃ γ < δ, α ≤ γ ∧ ∃ η, Possible c η ∧
      ∃ d : Point θ → Point τ, LadderWindow x d (#A) η α γ δ β := by
  have : Nonempty (Point θ) := point_nonempty hθ
  obtain ⟨p,hm,hp',hco⟩ := ladder_above hl hd
  have hreg (i) : ((x ∘ p) i).IsRegular := (ha (p i)).1
  have hprog (i) : θ < (x ∘ p) i := hi (p i)
  have hsize (i) := (mk_ord_toType θ).trans_lt (hprog i)
  have hsmall (T : Set (Point θ)) (i) (_ : i ∈ T) : #T < x (p i) :=
    (mk_set_le T).trans_lt (hsize i)
  have hf := factors_of_strictMono hθ hreg (hx.comp hm)
  obtain ⟨η,e,h⟩ := normalize_point_ladder hθ hreg hprog
  obtain ⟨hη,m,T,_,hw,hsep⟩ := h.blocks hθ hA hr hp (fun i => ha (p i)) hprog hf
  refine ⟨p (m β),(hp' _).2,(hp' _).1,η,hη,p ∘ e,hm.comp h.strictMono,?_,?_,?_,
    (h.tcf hreg hsize).2,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hp' (e i)
  · intro j hj
    obtain ⟨i,hi'⟩ := hco j hj
    exact ⟨i,hi'.trans (hm.monotone (h.strictMono.id_le i))⟩
  · refine lt_of_le_of_lt (csSup_le ⟨_,α,hl,rfl⟩ ?_) (h.above hf hsize)
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨i,hi'⟩ := hco j hj
    exact (hx.monotone hi').trans (hf.below i).le
  · rw [range_comp]
    exact greatest_onSupport_image (fun i => (ha i).1) (hsmall _)
      (h.max_on hreg hsize Subset.rfl (isCofinal_range_of_strictMono h.strictMono))
  refine ⟨fun i => p '' T i.val,fun i => ?_,?_⟩
  · obtain ⟨_,ht,hInf,hcard,hmax⟩ := hw i.val
    refine ⟨?_,hInf.image hm.injective.injOn,mk_image_le.trans hcard,
      greatest_onSupport_image (fun j => (ha j).1) (hsmall _) hmax⟩
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨range_comp p e ▸ mem_image_of_mem p (ht hu),(hp' u).1,hm (hsep i.property hu)⟩
  · rintro i j hij _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact hm (lt_of_lt_of_le (hsep hij hu) ((hw j.val).1 hv))

/-- A single common bounded window below stationary many distinct cuts.
No assumption is made on whether the lengths of these ladders are high. -/
theorem ladder_windows_stationary (hθ : θ.IsRegular) (hτ : τ.IsRegular)
    (hθτ : θ < τ) (hA : #A < θ)
    (hr : ∀ i, (c i).IsRegular) (hp : ∀ i, #A < c i)
    (hx : StrictMono x) (ha : ∀ i, Possible c (x i)) (hi : ∀ i, θ < x i)
    (α : Point τ) (β : Point θ) :
    ∃ γ ≥ α, PcfProject.Stationary
      {δ | γ < δ ∧ Order.cof (Iio δ) = θ ∧ ∃ η, Possible c η ∧
        ∃ d : Point θ → Point τ, LadderWindow x d (#A) η α γ δ β} := by
  classical
  have : NoMaxOrder (Point τ) := Cardinal.noMaxOrder hτ.aleph0_le
  have ho : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans hτ.cof_ord
  have hω := ho.trans_ne (hθ.aleph0_le.trans_lt hθτ).ne'
  obtain ⟨z,hz⟩ := exists_gt α
  let S := CofinalityPoints (Point τ) θ ∩ Ici z
  have hs : PcfProject.Stationary S := PcfProject.stationary_inter_isClub hω
    (cofinalityPoints_stationary hθ hτ hθτ) (PcfProject.isClub_Ici z)
  have : Nonempty (Point τ) := ⟨α⟩
  choose! g hg hw using fun δ (hδ : δ ∈ S) =>
    ladder_window_at_cut hθ hA hr hp hx ha hi (hz.trans_le hδ.2) hδ.1.2 β
  obtain ⟨γ,D,hD,hstat,hγ⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hω (smallInitialSegments_ord_toType_of_isRegular hτ) hs (f := g) hg
  obtain ⟨δ,hδ,_⟩ := PcfProject.stationary_isCofinal hstat α
  refine ⟨γ,(hw δ (hD hδ)).1.trans_eq (hγ hδ),?_⟩
  intro C hC
  obtain ⟨i,hd,hc⟩ := hstat C hC
  have hiD := hD hd
  refine ⟨i,⟨(hγ hd).symm.trans_lt (hg _ hiD),hiD.1.2,?_⟩,hc⟩
  rw [← show g i = γ from hγ hd]
  exact (hw i hiD).2

/-- If **no** high product exists on the prescribed labels, every proper
ordinal number of bounded, separated witnesses can be forced into a single
window. Even the prices can be chosen strictly increasing on a stationary
set of cuts and cofinal in L. This is a necessary obstruction, not a claim
that arbitrary low prices conversely rule out a high ladder. -/
theorem ladder_concentration_of_not_high (hθ : θ.IsRegular) (hτ : τ.IsRegular)
    (hθτ : θ < τ) (hA : #A < θ)
    (hr : ∀ i, (c i).IsRegular) (hp : ∀ i, #A < c i)
    (hx : StrictMono x) (ha : ∀ i, Possible c (x i)) (hi : ∀ i, θ < x i)
    (hf : Factors x L)
    (hn : ¬ ∃ d : Point θ → Point τ, StrictMono d ∧
      ∃ η, L ≤ η ∧ η.IsRegular ∧ HasTrueCofinality
        (frame (x ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η))
    (α : Point τ) (β : Point θ) :
    ∃ γ ≥ α, ∃ (D : Set (Point τ)) (y : Point τ → Cardinal.{u}),
      PcfProject.Stationary D ∧ StrictMonoOn y D ∧ (∀ μ < L, ∃ δ ∈ D, μ < y δ) ∧
      ∀ δ ∈ D, γ < δ ∧ Order.cof (Iio δ) = θ ∧ y δ < L ∧ Possible c (y δ) ∧
        ∃ d : Point θ → Point τ, LadderWindow x d (#A) (y δ) α γ δ β := by
  classical
  obtain ⟨γ,hγ,hs⟩ := ladder_windows_stationary hθ hτ hθτ hA hr hp hx ha hi α β
  let S := {δ | γ < δ ∧ Order.cof (Iio δ) = θ ∧ ∃ η, Possible c η ∧
    ∃ d : Point θ → Point τ, LadderWindow x d (#A) η α γ δ β}
  choose! y hy wy using fun δ (hδ : δ ∈ S) => hδ.2.2
  have hlo (δ) (hδ : δ ∈ S) : y δ < L := by
    obtain ⟨d,hw⟩ := wy δ hδ
    exact lt_of_not_ge fun he => hn ⟨d,hw.mono,y δ,he,(hy δ hδ).1,hw.tcf⟩
  have above (δ) (hδ : δ ∈ S) (i) (hl : i < δ) : x i < y δ := by
    obtain ⟨_,hw⟩ := wy δ hδ
    exact (le_csSup Cardinal.bddAbove_of_small (mem_image_of_mem x hl)).trans_lt hw.above
  have : Nonempty (Point τ) := ⟨α⟩
  choose! g hg using fun δ (hδ : δ ∈ S) => hf.tend _ (hlo δ hδ)
  have hu := hθ.aleph0_le.trans_lt hθτ
  obtain ⟨C,hC,hcl⟩ := club_closed_below hτ hu g
  have hd : PcfProject.Stationary (S ∩ C) := PcfProject.stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hτ hu) hs hC
  refine ⟨γ,hγ,S ∩ C,y,hd,?_,?_,fun δ hδ =>
    ⟨hδ.1.1,hδ.1.2.1,hlo δ hδ.1,hy δ hδ.1,wy δ hδ.1⟩⟩
  · intro i hi' j hj hij
    exact (hg i hi'.1 _ le_rfl).trans (above j hj.1 _ (hcl j hj.2 i hij))
  · intro μ hμ
    have : NoMaxOrder (Point τ) := Cardinal.noMaxOrder hτ.aleph0_le
    obtain ⟨i,hb⟩ := hf.tend μ hμ
    obtain ⟨z,hz⟩ := exists_gt i
    obtain ⟨δ,hδ,hl⟩ := PcfProject.stationary_isCofinal hd z
    exact ⟨δ,hδ,(hb _ le_rfl).trans (above δ hδ.1 i (hz.trans_le hl))⟩

/-- A nonempty bounded part of the window contains a single small witness
for its exact maximum. -/
theorem LadderWindow.small_block {d : Point θ → Point τ} {κ η : Cardinal.{u}}
    {α γ δ : Point τ} {i β : Point θ} (w : LadderWindow x d κ η α γ δ β) (hi : i < β) :
    ∃ W ⊆ Ico α γ, W.Infinite ∧ #W ≤ κ ∧ IsGreatest {ρ | OnSupport x W ρ} η := by
  obtain ⟨V,hV,_⟩ := w.blocks
  obtain ⟨hs,hb⟩ := hV ⟨i,hi⟩
  exact ⟨_,hs.trans inter_subset_right,hb⟩

/-- It suffices to bound only the low maxima on small infinite subblocks
of each bounded window. The bound may depend on γ, but α must be fixed. -/
theorem original_high_of_bounded_windows (hθ : θ.IsRegular) (hτ : τ.IsRegular)
    (hθτ : θ < τ) (hA : #A < θ)
    (hr : ∀ i, (c i).IsRegular) (hp : ∀ i, #A < c i)
    (hx : StrictMono x) (ha : ∀ i, Possible c (x i)) (hi : ∀ i, θ < x i)
    (hf : Factors x L) (α : Point τ)
    (hb : ∀ γ ≥ α, ∃ μ < L, ∀ W ⊆ Ico α γ, W.Infinite → #W ≤ #A →
      ∀ η < L, IsGreatest {ρ | OnSupport x W ρ} η → η ≤ μ) :
    ∃ d : Point θ → Point τ, StrictMono d ∧
      ∃ η, L ≤ η ∧ η.IsRegular ∧ HasTrueCofinality
        (frame (x ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η) := by
  by_contra hn
  have : NoMaxOrder (Point θ) := Cardinal.noMaxOrder hθ.aleph0_le
  obtain ⟨i⟩ := point_nonempty hθ
  obtain ⟨β,hβ⟩ := exists_gt i
  obtain ⟨γ,hγ,D,y,_,_,hco,hw⟩ :=
    ladder_concentration_of_not_high hθ hτ hθτ hA hr hp hx ha hi hf hn α β
  obtain ⟨μ,hμ,hb'⟩ := hb γ hγ
  obtain ⟨δ,hδ,hlt⟩ := hco μ hμ
  obtain ⟨_,_,hl,_,_,w⟩ := hw δ hδ
  obtain ⟨W,hs,hInf,hW,hm⟩ := w.small_block hβ
  exact hlt.not_ge (hb' W hs hInf hW (y δ) hl hm)

/-- Alternatively, the low maxima in each bounded window may be listed
by fewer than τ labels. The lists need not agree on different windows. -/
theorem original_high_of_thin_catalogues (hθ : θ.IsRegular) (hτ : τ.IsRegular)
    (hθτ : θ < τ) (hA : #A < θ)
    (hr : ∀ i, (c i).IsRegular) (hp : ∀ i, #A < c i)
    (hx : StrictMono x) (ha : ∀ i, Possible c (x i)) (hi : ∀ i, θ < x i)
    (hf : Factors x L) (α : Point τ)
    (hb : ∀ γ ≥ α, ∃ (Z : Type u) (v : Z → Cardinal.{u}), #Z < τ ∧
      ∀ W ⊆ Ico α γ, W.Infinite → #W ≤ #A →
        ∀ η < L, IsGreatest {ρ | OnSupport x W ρ} η → ∃ z, v z = η) :
    ∃ d : Point θ → Point τ, StrictMono d ∧
      ∃ η, L ≤ η ∧ η.IsRegular ∧ HasTrueCofinality
        (frame (x ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η) := by
  by_contra hn
  have : NoMaxOrder (Point θ) := Cardinal.noMaxOrder hθ.aleph0_le
  obtain ⟨i⟩ := point_nonempty hθ
  obtain ⟨β,hβ⟩ := exists_gt i
  obtain ⟨γ,hγ,D,y,hstat,hm,_,hw⟩ :=
    ladder_concentration_of_not_high hθ hτ hθτ hA hr hp hx ha hi hf hn α β
  obtain ⟨Z,v,hZ,hb'⟩ := hb γ hγ
  have listed (δ : D) : ∃ z, v z = y δ.val := by
    obtain ⟨_,_,hl,_,_,w⟩ := hw δ.val δ.property
    obtain ⟨W,hs,hInf,hW,hmax⟩ := w.small_block hβ
    exact hb' W hs hInf hW (y δ.val) hl hmax
  choose z hz using listed
  have hinj : Function.Injective z := by
    intro δ ε he
    exact Subtype.ext (hm.injOn δ.property ε.property
      ((hz δ).symm.trans ((congrArg v he).trans (hz ε))))
  have ho : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans hτ.cof_ord
  exact hZ.not_ge (ho.ge.trans ((Order.cof_le (PcfProject.stationary_isCofinal hstat)).trans
    (mk_le_of_injective hinj)))

end InfinitaryCombinatorics.PCF
