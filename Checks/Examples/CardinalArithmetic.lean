import InfinitaryCombinatorics

/-! 奇异基数算术、生成元、修正 GCH 与 SSH。 -/

open Set Cardinal InfinitaryCombinatorics

section BooleanLayersExample
open PCF Forcing
universe w

example {B I : Type w} [CompleteBooleanAlgebra B] [LinearOrder I] [WellFoundedLT I]
    {σ μ : Cardinal.{w}} (hs : ℵ₀ ≤ σ) (hm : ℵ₀ ≤ μ) (he : μ ^ ((2 : Cardinal.{w}) ^ σ) = μ)
    (hi : #I ≤ 2 ^ μ) (hcc : ChainCondition σ B) (F : I → Set B)
    (hF : Monotone F) (hf : ∀ i, BoolStage (F i)) (hc : ∀ i, LinkedOn (F i) μ)
    (hd : ∀ i, MeetRich (F i) σ) : LinkedOn (⋃ i, F i) μ :=
  linked_rich_layers hs hm he (cantor σ).le
    (fun _ h => power_le_power_left (by simp) h.le) hi hcc hF hf hc hd

end BooleanLayersExample

section CCCLinkedExample
open PCF Forcing
open scoped Ordinal
universe w

example {B : Type w} [BooleanAlgebra B] {μ : Cardinal.{w}}
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → A.Countable)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< (ℶ_ ω) = μ) (hb : #B ≤ 2 ^ μ) :
    LinkedOn (univ : Set B) μ :=
  ccc_linked hcc hm hp hb

end CCCLinkedExample

section RevisedKnasterExample
open PCF Forcing
open scoped Ordinal
universe w

example {V I : Type w} {Q : I → Type w} [∀ i, Preorder (Q i)] {μ : Cardinal.{w}}
    (hcc : ∀ i, CCC (Q i)) (hm : ℵ₀ ≤ μ) (hp : μ ^< (ℶ_ ω) = μ)
    (hi : #I < ℶ_ ω) (hv : μ < (#V).ord.cof) (hb : #V ≤ 2 ^ μ) (f : V → ∀ i, Q i) :
    ∃ T : Set V, #T = #V ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ i, Compatible (f x i) (f y i) :=
  revised_knaster_family hcc
    (isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit)
    (beth_zero.symm.trans_lt (beth_strictMono Ordinal.omega0_pos)) hm hp hi hv hb f

end RevisedKnasterExample

section ChainKnasterExample
open PCF
universe w

example {B : Type w} [BooleanAlgebra B] {κ μ : Cardinal.{w}}
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ)
    (hk : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (hp : μ ^ bethOmegaAbove κ = μ) (hb : #B ≤ 2 ^ μ) :
    LinkedOn (univ : Set B) μ :=
  (chain_consequences hcc hk hm hp).1 hb

end ChainKnasterExample

section FreeSpectrumExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}
    (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (b : Point (Order.succ κ) → Cardinal.{w}) (hb : ∀ x, Possible a (b x)) :
    ¬ ∀ x, (belowIdeal b (b x)).Small (· ∈ (Iio x)) := by
  obtain ⟨x,ν,hν,h⟩ := spectrum_no_long_free hk hi hr hp hb
  exact fun he => hν.not_gt ((below_iff_onSupport (fun y => (hb y).1)).mp (he x) ν h)

end FreeSpectrumExample

section LocalizationExample
open PCF
universe w

example {I X : Type w} {a : I → Cardinal.{w}} {b : X → Cardinal.{w}}
    {τ : Cardinal.{w}} (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x) (h : Possible b τ) :
    ∃ S : Set X, #S ≤ #I ∧ Possible (fun x : S => b x.val) τ := by
  obtain ⟨S,_,hs,ho⟩ := spectrum_localization hr hp hb hx h
  exact ⟨S,hs,(possible_restrict_iff (fun x => (hb x).1) S).mpr ho⟩

end LocalizationExample

section ClubRepresentationExample
open PCF
universe w

example {μ κ : Cardinal.{w}} (hm : μ.IsSingular) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {c : Point κ → Cardinal.{w}} (hp : ∀ i, κ ≤ c i)
    (ha : Factors (fun i => Order.succ (c i)) μ)
    (hc : ∀ j ∈ PcfProject.StrictLimitPoints (univ : Set (Point κ)),
      c j ≤ ⨆ i : Iio j, c i.val) :
    ∃ C : Set (Point κ), IsClub C ∧ ∀ S ⊆ C, ∀ ν,
      OnSupport (fun i => Order.succ (c i)) S ν → ν ≤ Order.succ μ := by
  obtain ⟨C,hC,hmax,_⟩ := club_representation hm hk hu hp ha hc
  exact ⟨C,hC,fun _ hS _ h => hmax.2 ((possible_restrict_iff ha.regular C).mpr (h.mono hS))⟩

end ClubRepresentationExample

section ContinuousResponsesExample
open PCF
universe w

example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    ∃ c : Point μ.ord.cof → Cardinal.{w}, StrictMono c ∧
      (∀ i, μ.ord.cof ≤ c i ∧ c i < μ) ∧
      ∃ C : Set (Point μ.ord.cof), IsClub C ∧
        Nonempty (TailScale (fun i : C => Order.succ (c i.val)) (Point (Order.succ μ))) := by
  obtain ⟨c,hb,hc,hp,_,_,C,hC,_,_,_,hsc⟩ := singular_club_representation hm hu
  exact ⟨c,hc,fun i => ⟨hp i,hb i⟩,C,hC,hsc⟩

end ContinuousResponsesExample

section LadderBoundsExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {κ L : Cardinal.{w}}
    (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hL : Order.IsSuccLimit L) (hl : Order.succ (Order.succ (Order.succ κ)) < L.ord.cof)
    (δ : Cardinal.{w}) (hd : δ < L) :
    ∃ ν, ν.IsRegular ∧ δ < ν ∧ ν < L ∧ ¬ Possible a ν := by
  have h := hl.trans_le (Ordinal.cof_le_card L.ord |>.trans_eq (card_ord L))
  obtain ⟨γ,hg,hg',hnot⟩ := spectrum_successor_gap hk hi hr hp hL hl
    (le_max_left _ δ) (max_lt h hd)
  have hl' := (le_max_left _ δ).trans hg
  have hi' := hk.trans (Order.le_succ _ |>.trans (Order.le_succ _ |>.trans
    (Order.le_succ _ |>.trans hl')))
  exact ⟨_,isRegular_succ hi',Order.lt_succ_of_le ((le_max_right _ _).trans hg),
    hL.succ_lt hg',hnot⟩

end LadderBoundsExample

section RegularIntervalExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {μ ν τ σ : Cardinal.{w}}
    (ha : RegularInterval a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : CompletePossible a σ μ) (ht : CompletePossible a σ τ)
    (hn : ν.IsRegular) (hl : μ ≤ ν) (hu : ν ≤ τ) : CompletePossible a σ ν := by
  obtain ⟨i,hi⟩ := (hm.possible hr).lower hr
  exact ha.complete_no_holes hr hp ht i hn (hi.trans hl) hu

end RegularIntervalExample

section IntervalSizeExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} (hi : #I = ℵ₀)
    (ha : RegularInterval a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, ℵ₀ < a i) :
    #{ν // Possible a ν} < lift.{w+1} (ℵ_ (4 : Ordinal.{w})) := by
  have h := ha.spectrum_size_lt hr (fun i => hi.trans_lt (hp i))
  rw [hi] at h
  simpa only [← aleph_zero, succ_aleph] using! h

end IntervalSizeExample

section FourthSuccessorExample
open PCF
universe w

example (h : (2 : Cardinal.{w}) ^ ℵ₀ < ℵ_ Ordinal.omega0) :
    (ℵ_ Ordinal.omega0.{w}) ^ ℵ₀ < ℵ_ (Ordinal.omega (4 : Ordinal.{w})) := by
  have h' := aleph_omega_fourth_cof.{w}
  rw [fixedSets_cof_eq_power (le_refl ℵ₀) (by simp) (by simpa only [Point,mk_ord_toType] using h),
    Point,mk_ord_toType] at h'
  exact h'

end FourthSuccessorExample

section SeparatedProductsExample
open PCF PcfProject
universe w

example {I : Type w} {a : I → Cardinal.{w}} {J : Ideal I} {τ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame a J) (length τ)) (hp : 2 ^ #I < τ) :
    ∃ F : Set (Section a), τ ≤ #F ∧ ProductSeparated J F ∧ PositiveReader J F := by
  have hl := tcf_le_disagreementNumber hr hj ht h
  obtain ⟨F,hF,hs,hread⟩ := separated_realization hj (hp.trans_le hl)
  exact ⟨F,hl.trans_eq hF.symm,hs,hread⟩

end SeparatedProductsExample

section DisagreementCutExample
open PCF PcfProject
universe w

example {I : Type w} {a : I → Cardinal.{w}} {J : Ideal I} {τ L σ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper) (ht : τ.IsRegular)
    (hc : SetIdeal.CompleteBelow J σ) (hu : ℵ₀ < σ)
    (h : HasTrueCofinality (frame a J) (length τ)) (hp : 2 ^ #I < L) (hl : L ≤ τ) :
    ∃ b : I → Cardinal.{w}, (∀ i, 0 < b i ∧ b i ≤ a i) ∧
      disagreementNumber J (fun i => Point (b i)) = L := by
  obtain ⟨b,hb,he⟩ := exists_disagreement_cut hj hc hu hp
    (hl.trans (tcf_le_disagreementNumber hr hj ht h))
  exact ⟨b,fun i => ⟨(hb i).1,(hb i).2.trans_eq (mk_ord_toType _)⟩,he⟩

end DisagreementCutExample

section ProductBoxesExample
open PCF PcfProject
universe w

example {I X : Type w} {A : I → Type w} {J : Ideal I} {σ θ : Cardinal.{w}}
    (hj : J.IsProper) (hs : σ.IsRegular) (hi : #I < σ) (ht : σ ≤ θ)
    (hpow : ∀ r < σ, r ^ #I < σ) (hθ : θ ^ #I = θ) (hl : θ < #X)
    (he : disagreementNumber J A = #X)
    (hc : ∀ i, covSize (A i) θ θ σ = #(A i)) :
    ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C = θ) ∧
      ∀ S : Set X, #S = θ → ∃ F ⊆ P, #F < σ ∧ S ⊆ ⋃₀ F := by
  apply (cover_iff_exact_size (hs.aleph0_le.trans ht) hl.le).mp
  have h := product_boxes hj hs hi ht hpow hl he (fun i =>
    CoverBound.enlarge (covSize_spec le_rfl (one_lt_aleph0.trans_le hs.aleph0_le)).1 (hc i).le)
  rwa [hθ] at h

end ProductBoxesExample

section SingularBoxesExample
open PCF PcfProject
universe w

example {I X : Type w} {A : I → Type w} {J : Ideal I} {σ θ : Cardinal.{w}}
    (hj : J.IsProper) (hs : σ.IsRegular) (hi : #I < σ) (hst : σ < θ)
    (hpow : ∀ r < σ, r ^ #I < σ) (ht : θ.IsStrongLimit) (hc : θ.ord.cof < σ)
    (hl : θ < #X) (he : disagreementNumber J A = #X)
    (ha : ∀ i, θ ≤ #(A i)) (hcov : ∀ i, CoverBound (A i) θ θ σ #(A i)) :
    ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C ≤ θ) ∧
      ∀ S : Set X, #S ≤ θ → ∃ F ⊆ P, #F < σ ∧ ⋃₀ F = S :=
  singular_product_boxes hj hs hi hst hpow ht hc hl he (fun i => Or.inr (ha i)) hcov

end SingularBoxesExample

section ExactRevisedEndpointExample
open PCF
universe w

example {θ L : Cardinal.{w}} (ht : θ.IsStrongLimit) (hs : θ.IsSingular) (hl : θ ≤ L) :
    ∃ σ < θ, exactRevisedPower L σ θ = L := by
  obtain ⟨σ,hσ,_,_,h⟩ := revised_gch_endpoint ht hs hl
  exact ⟨σ,hσ,h σ le_rfl θ (one_lt_aleph0.le.trans ht.aleph0_le) le_rfl⟩

end ExactRevisedEndpointExample

section StrictRevisedPowersExample
open PCF
universe w

example {θ σ L : Cardinal.{w}} (hl : θ < L) (hs : σ.IsRegular)
    (hu : ℵ₀ < σ) (hst : σ < θ) (hp : ∀ r < θ, 2 ^ r ≤ L)
    (ht : θ.IsRegular) (hc : SmallProductTest L θ σ L) :
    strictExactRevisedPower L σ θ = L :=
  (strictExactRevisedPower_eq_iff ht hl hs hu hst hp).mpr hc

example {θ σ L : Cardinal.{w}} (hl : θ < L) (hs : σ.IsRegular)
    (hu : ℵ₀ < σ) (hst : σ < θ) (hp : ∀ r < θ, 2 ^ r ≤ L)
    (ht : θ.ord.cof < σ) (hc : exactRevisedPower L σ θ = L) :
    SmallProductTest L θ σ L :=
  (exactRevisedPower_eq_iff ht hl hs hu hst hp).mp hc

end StrictRevisedPowersExample

section ProductCompletionExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {S : Set I} {L σ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : σ.IsRegular)
    (h : (completion (belowIdeal a (Order.succ L)) hs).Small (· ∈ S)) :
    ∃ D : Set (Section (fun i : S => a i.val)), #D ≤ L ∧
      JointlyCofinal (fun i : S => a i.val) σ D := by
  obtain ⟨D,hD,hd⟩ := (jointCofinality_spec (fun i : S => hr i.val)
    (one_lt_aleph0.trans_le hs.aleph0_le)).1
  exact ⟨D,hD.trans ((completion_small_iff_joint_le hr hp hs).mp h),hd⟩

end ProductCompletionExample

section StationaryCoversExample
open PCF
universe w

example {σ μ : Cardinal.{w}} {c : Point σ → Cardinal.{w}} {S : Set (Point σ)}
    (hm : μ.IsSingular) (he : μ.ord.cof = σ) (hu : ℵ₀ < σ) (hc : Monotone c)
    (hi : ∀ i, σ ≤ c i) (ha : Factors (fun i => Order.succ (c i)) μ)
    (hcont : ∀ i ∈ PcfProject.StrictLimitPoints (univ : Set (Point σ)),
      c i ≤ ⨆ j : Iio i, c j.val)
    (hS : Stationary S) (hcf : ∀ i ∈ S, ℵ₀ ≤ Order.cof (Iio i))
    (h : ∀ i ∈ S, strictCov (Point (c i)) (c i) σ ℵ₀ ≤ Order.succ (c i)) :
    strictCov (Point μ) μ (Order.succ σ) 2 = Order.succ μ :=
  stationary_cover_eq hm he hu le_rfl hu hc hi ha hcont hS hcf h

end StationaryCoversExample

section LocalHullComparisonExample
open PCF
universe w

example {κ μ : Cardinal.{w}} (hi : ℵ₀ ≤ κ) (M N : Set (Point μ))
    (hc : IsCofinal (M ∩ N))
    (hb : ∀ x, #(Iio x) < κ → x ∈ N)
    (ha : ∀ y ∈ M ∩ N, (#(Iio y)).IsRegular → κ < #(Iio y) →
      ∀ x ∈ M, x < y → ∃ z ∈ M ∩ N, x ≤ z ∧ z < y)
    {h : Point μ → Point μ → Point μ} (hh : CofinalTable h)
    (hm : ∀ y ∈ M, ∀ x ∈ M, h y x ∈ M)
    (hn : ∀ y ∈ N, ∀ x ∈ N, h y x ∈ N) :
    M ⊆ N :=
  hh.subset hm hn hb hc fun _ hy he ht =>
    ha _ hy (cofAnchor_regular he (hi.trans ht.le)) ht

end LocalHullComparisonExample

section SparseCutsExample
open PCF
universe w
example {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {V : Set (Section a)}
    {μ θ L : Cardinal.{w}} (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hV : #V ≤ L) (hL : θ < L) :
    CoverBound (Point μ) θ θ 2 L :=
  hv.sparse_cover hr ht hx ha hb hall hV hL
end SparseCutsExample

section SparseReadingExample
open PCF
universe w
example {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {μ θ L : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ) (hI : #I ≤ μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hL : θ < L) :
    (∃ V : Set (Section a), #V ≤ L ∧ AdaptiveCuts a (Order.succ θ) V) ↔
      CoverBound (Point μ) θ θ 2 L :=
  sparse_cuts_iff hr ht hx hI ha hb hall hL
end SparseReadingExample

section UniformRowsExample
open PCF
universe w
example {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {μ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, Order.succ ℵ₀ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ ℵ₀ < ν → ν ≤ μ → ν ∈ range a)
    (htail : ∀ ν ≤ μ, ν.IsSingular → ν.ord.cof ≤ ℵ₀ → Order.succ ℵ₀ < ν →
      ∃ d, SparseTail a (Order.succ ℵ₀) ν d) :
    CoverBound (Point μ) ℵ₀ ℵ₀ 2 (Order.succ μ) :=
  cover_of_sparse_tails hr le_rfl ha hb hall htail
end UniformRowsExample

section SparseDominationExample
open PCF
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ δ : Cardinal.{w}}
    (h : StrictCoverBound (Point μ) μ δ 2 (Order.succ μ))
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) :
    ∃ d, SparseTail a δ μ d ∧
      ∀ s t, s < t → ∃ ξ < μ, ∀ i, ξ < a i → d s i < d t i := by
  obtain ⟨D,hD,hd⟩ := h.sparse_dominating hm.aleph0_le hr
  exact hd.to_increasing hm hr hD
end SparseDominationExample

section CountableDominationExample
open PCF
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ : Cardinal.{w}}
    {d : Point (Order.succ μ) → Section a} (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (h : SparseUniversal a (Order.succ ℵ₀) μ d) :
    ∃ D : Set (Section a), #D ≤ Order.succ μ ∧ SparseDominating a (Order.succ ℵ₀) μ D := by
  haveI : Infinite (Point (Order.succ μ)) := aleph0_le_mk_iff.mp
    ((hm.aleph0_le.trans (Order.le_succ _)).trans_eq (mk_ord_toType _).symm)
  obtain ⟨D,hD,hd⟩ := h.dominating (aleph0_pos.trans_le hm.aleph0_le) hr
  exact ⟨D,hD.trans_eq (mk_ord_toType _),hd⟩
end CountableDominationExample

section FixedUniversalityExample
open PCF
universe w
example {M : Cardinal.{w}} (ssh : ShelahStrong.{w}) (h : FixedPointUniform M)
    {X : Type w} {κ : Cardinal.{w}} (he : #X ≤ M) (hk : ℵ₀ ≤ κ)
    (hx : κ < #X) (hc : (#X).ord.cof ≤ κ) :
    Order.cof (FixedSets X κ) = Order.succ #X := by
  rw [(ssh.uniform_reduction).mp h X κ hk hx he,if_pos hc]
end FixedUniversalityExample

section SparseObstructionsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ δ : Cardinal.{w}}
    {P : Set (Set I)} (ssh : ShelahStrong.{w}) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ)
    (hp : #P ≤ Order.succ μ) (hs : ∀ S ∈ P, #S < μ)
    (hh : ∀ U : Ideal I, U.IsUltrafilterDual → (∀ ξ < μ, U.Eventually fun i => ξ < a i) →
      (∃ S : Set I, #S < δ ∧ U.Eventually (· ∈ S)) → ∃ T ∈ P, U.Eventually (· ∈ T)) :
    ∃ d : Point (Order.succ μ) → Section a, SparseUniversal a δ μ d := by
  obtain ⟨d,_,hd⟩ := ssh.uniform_catalogue hm hr ha hp hs
  exact ⟨d,fun U hu ht he => hd U ht (hh U hu ht he)⟩
end SparseObstructionsExample

section ImageCofinalityExample
open PCF PcfProject
universe w
example {I X : Type w} {a : I → Cardinal.{w}} {σ : Cardinal.{w}}
    (A : Ideal X) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (h : ∀ τ, ¬ ImagePossible A a σ τ) :
    imageCofinality A a σ = 0 := by
  have he := imageCofinality_spec A hr (one_lt_aleph0.trans_le hs.aleph0_le)
  exact le_bot_iff.mp (he.2 ((imageCofinal_iff hr hp hs).mpr fun τ ht => (h τ ht).elim))
end ImageCofinalityExample

section ImageCoveringExample
open PCF PcfProject
universe w
example {I X Y : Type w} {A : Ideal Y} {a : I → Cardinal.{w}} {σ κ τ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hs : 1 < σ) (ht : #Y ≤ κ) (h : ImagePossible A a σ τ) : τ ≤ imageCov A X κ σ :=
  (h.product_le hr hs).trans ((show ImageCoverBound A X κ σ (imageCov A X κ σ) from
    (imageCov_spec A X ht hs).1).product_le hr ha hb hs)
end ImageCoveringExample

section ImageRepresentationsExample
open PCF PcfProject
universe w
example {B Y : Type w} {A : Ideal Y} {b : B → Cardinal.{w}} {L σ κ : Cardinal.{w}}
    (hj : A.IsProper) (hk : ℵ₀ ≤ κ) (ht : #Y ≤ κ) (hl : κ < L) (hs : 1 < σ)
    (hr : ∀ i, (b i).IsRegular) (hb : ∀ i, κ < b i)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ L → ρ ∈ Set.range b) :
    L + sSup (ImageValues A L κ σ) ≤ imageCofinality A b σ := by
  rw [← imageSpectrum_eq hj hk ht hl]
  exact csSup_le' fun _ h => imageSpectrum_product_le h hr hb hall hs
end ImageRepresentationsExample

section ImageRefinementExample
open PCF PcfProject
universe w
example {X Y : Type w} {A : Ideal Y} {κ σ : Cardinal.{w}}
    (hj : A.IsProper) (hc : SetIdeal.CompleteBelow A σ) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hst : σ ≤ #Y) (ht : #Y ≤ κ) (hl : κ < #X) :
    ∃ (I : Type w) (a : I → Cardinal.{w}), Function.Injective a ∧
      (∀ ρ, ρ ∈ Set.range a ↔ ρ.IsRegular ∧ κ < ρ ∧ ρ ≤ #X) ∧
      imageCov A X κ σ = imageCofinality A a σ ∧
      imageCofinality A a σ = sSup (ImageSpectrum A #X κ σ) ∧
      imageCofinality A a σ = #X + sSup (ImageValues A #X κ σ) := by
  have hk := hs.aleph0_le.trans (hst.trans ht)
  obtain ⟨δ,hδ⟩ := mem_range_aleph_iff.mpr (hk.trans (hl.le.trans (Order.le_succ _)))
  obtain ⟨S,b,_,hr',hp',hb',_,hall'⟩ := full_aleph_interval hδ hk
  obtain ⟨U,_,hin,hU⟩ :=
    (show Set.SurjOn b Set.univ (b '' Set.univ) from Set.Subset.rfl).exists_subset_injOn_image_eq
  let a (i : U) := b i.val
  have hr (i : U) : (a i).IsRegular := hr' _
  have hp (i : U) : κ < a i := hp' _
  have hb (i : U) : a i < Order.succ #X := hb' _
  have hall (ρ) (hr : ρ.IsRegular) (hp : κ < ρ) (hb : ρ < Order.succ #X) : ρ ∈ Set.range a := by
    have hv := hall' ρ hr hp hb
    rw [← Set.image_univ,← hU] at hv
    obtain ⟨i,hi,he⟩ := hv
    exact ⟨⟨i,hi⟩,he⟩
  have he := imageCov_eq_cofinality hj hc hs hu hst ht hl hr hp
    (fun i => Order.lt_succ_iff.mp (hb i))
    (fun ρ h h₁ h₂ => hall ρ h h₁ (Order.lt_succ_iff.mpr h₂))
  refine ⟨U,a,(fun i j e => Subtype.ext (hin i.property j.property e)),?_,he,he.symm.trans (imageCov_eq_spectrum hj hc hs hu hst ht hl),
    he.symm.trans (image_cov_pp hj hc hs hu hst ht hl)⟩
  intro ρ
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨hr i,hp i,Order.lt_succ_iff.mp (hb i)⟩
  · exact fun h => hall ρ h.1 h.2.1 (Order.lt_succ_iff.mpr h.2.2)
end ImageRefinementExample

section DiagonalCoveringExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (J : Ideal (Point κ)) :
    (normalHull hk hu J).IsProper ↔
      ∃ K : Ideal (Point κ), K.IsProper ∧ IsNormalIdeal K ∧ Ideal.Le J K := by
  constructor
  · exact fun h => ⟨_,h,normalHull_normal hk hu J,le_normalHull hk hu J⟩
  · rintro ⟨K,hK,hn,he⟩ h
    exact hK ((normalHull_le hk hu hn).mpr he _ h)
end DiagonalCoveringExample

section NormalSpectrumExample
open PCF PcfProject
universe w
example {κ τ : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (a : Point κ → Cardinal.{w}) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (ht : Possible a τ) :
    ∃ S : Set (Point κ), Generates a τ S ∧
      (NormalPossible a τ ↔ ¬ (normalHull hk hu (belowIdeal a τ)).Small (· ∈ S)) := by
  obtain ⟨S,h⟩ := progressive_generator hr (fun i => (mk_ord_toType _).trans_lt (hp i)) ht
  exact ⟨S,h,h.normalPossible_iff hk hu hr hp⟩
end NormalSpectrumExample

section NormalCofinalityExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {I : Type w} (a : I → Cardinal.{w}) (hi : #I ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) :
    normalCofinalityOn a (Set.univ : Set (Point κ → I)) =
      sSup {τ | ∃ p : Point κ → I, NormalPossible (a ∘ p) τ} := by
  rw [normalCofinalityOn_eq hk hu hr hp (fun i => hi.trans_lt (hp i))]
  simp [NormalSpectrumOn]
end NormalCofinalityExample

section NormalPseudopowersExample
open PCF PcfProject
universe w
example {κ L : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hL : κ < L)
    (h : ∀ ν : Cardinal.{w}, κ < ν → ν ≤ L → ν.ord.cof = κ → normalPP κ ν ≤ L) :
    sSup (NormalSpectrum κ L) = L := by
  rw [normalSpectrum_eq hk hu hL, add_eq_max (hu.trans hL).le]
  exact max_eq_left (csSup_le' fun _ ⟨_,hν,hv,hc,he⟩ => he.trans_le (h _ hν hv hc))
end NormalPseudopowersExample

section DiagonalSpectrumExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} {X : Type w}
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ ≤ #X)
    {a : Point κ → Cardinal.{w}} {τ : Cardinal.{w}} (ht : NormalPossible a τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X) :
    τ ≤ diagonalCov X κ := by
  have hc : DiagonalCoverBound X κ (diagonalCov X κ) := (diagonalCov_spec X hk hu hx).1
  obtain ⟨D,hD,hd⟩ := hc.cofinal hr ha hb
  exact ((hd id (Set.mem_univ _)).lower hk hu ht).trans hD
end DiagonalSpectrumExample

section NormalCovPPExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} {X : Type w} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hx : κ < #X) (h : ∀ ν : Cardinal.{w}, κ < ν → ν ≤ #X → ν.ord.cof = κ →
      normalPP κ ν ≤ #X) :
    ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C = κ) ∧
      ∀ g : Point κ → X, ∃ s : Point κ → P,
        Nonstationary {z | ¬ ∃ i < z, g z ∈ (s i).val} := by
  have hcov : DiagonalCoverBound X κ (diagonalCov X κ) := (diagonalCov_spec X hk hu hx.le).1
  rw [diagonal_cov_pp hk hu hx,add_eq_max (hu.trans hx).le,
    max_eq_left (csSup_le' (s := NormalValues κ #X) fun _ ⟨_,hν,hv,hc,he⟩ =>
      he.trans_le (h _ hν hv hc))] at hcov
  obtain ⟨P,hP,hc,hg⟩ := hcov
  refine ⟨P,hP,hc,fun g => ?_⟩
  obtain ⟨s,hs⟩ := hg g
  refine ⟨s,nonstationary_mono ?_ hs⟩
  exact fun z hz => ⟨trivial,hz⟩
end NormalCovPPExample

section NormalArithmeticExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} {X : Type w} (h : ShelahStrong.{w})
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ < #X) (hc : (#X).ord.cof ≠ κ) :
    diagonalCov X κ = #X := by
  rw [h.diagonal_cov hk hu hx,if_neg hc]
end NormalArithmeticExample

section GammaIdealImagesExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} (θ σ : Cardinal.{w})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    gammaCofinality a θ σ = sSup {τ | ∃ S : Set I, #S ≤ θ ∧
      CompletePossible (fun i : S => a i.val) σ τ} :=
  gammaCofinality_eq θ hr hp hs
end GammaIdealImagesExample

section GammaCovProductExample
open PCF PcfProject
universe w
example {X : Type w} {κ θ σ : Cardinal.{w}}
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ) (ht : θ ≤ κ) (hl : κ < #X) :
    sSup (GammaSpectrum #X κ θ σ) = gammaCofinality (regLabel κ #X) θ σ :=
  let c := cov_pp_window hs hu hst ht hl
  c.1.symm.trans c.2.2
end GammaCovProductExample

section GammaSupportSpectrumExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {θ σ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (hst : σ < θ) :
    gammaCofinalityStrict a θ σ = sSup {τ | ∃ S : Set I, #S < θ ∧
      CompletePossible (fun i : S => a i.val) σ τ} :=
  gammaCofinalityStrict_eq hr hp hs ((one_lt_aleph0.trans_le hs.aleph0_le).trans hst)
end GammaSupportSpectrumExample

section StrictCovWindowExample
open PCF PcfProject
universe w
example {X : Type w} {κ θ σ : Cardinal.{w}}
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) :
    sSup (GammaSpectrumStrict #X κ θ σ) = gammaCofinalityStrict (regLabel κ #X) θ σ :=
  let c := strictCov_four hs hu hst ht hl
  c.1.symm.trans c.2.2
end StrictCovWindowExample

section PpGeneratorTailsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {B : Set I} {μ : Cardinal.{w}}
    (h : Generates a (Order.succ μ) B) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (ha : PpProbe a μ)
    (hb : ∀ ξ < μ, ∃ i, ξ < a i ∧ a i < μ ∧ i ∉ B) :
    Order.succ μ < pseudopower μ := by
  refine ((ppAt_bounds hm le_rfl).1).lt_of_ne ?_
  intro e
  obtain ⟨ξ,hξ,hξ'⟩ := (h.tail_iff_pp hm hr hp ha).mpr e.symm
  obtain ⟨i,hi,hj,hn⟩ := hb ξ hξ
  exact hn (hξ' i hi hj)
end PpGeneratorTailsExample

section PpClubDichotomyExample
open PCF PcfProject
universe w
example {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hm : ∀ i, (k i).IsSingular)
    (hg : StrictMono k) (h : ContinuousBelow k) (hh : ∃ i, δ < k i)
    (hs : PcfProject.Stationary {i | pseudopower (k i) = Order.succ (k i)})
    (ht : ∀ i, Order.IsSuccLimit i → StarPcfBound k i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, pseudopower (k i) = Order.succ (k i) := by
  refine (pp_club_indices hd hu hm hg h hh IsClub.univ (fun i _ => ht i)).resolve_right ?_
  rintro ⟨C,hc,hb⟩
  obtain ⟨i,he,hi⟩ := hs C hc
  exact (hb i hi).ne (Eq.symm he)
end PpClubDichotomyExample

section SparseSuccessorCutsExample
open PCF PcfProject
universe w
example {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}} {D : Set (Point δ)}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k) (h : ContinuousBelow k)
    (hb : ∀ i, δ < k i) (he : ∀ i, k i < ℵ_ δ.ord)
    (hw : ∀ i ∈ D, Order.succ (k i) < pseudopower (k i)) (hs : PcfProject.Stationary D) :
    ∃ i ∈ D ∩ StrictLimitPoints D, ∃ τ,
      OnSupport (fun j => Order.succ (Order.succ (k j))) (D ∩ Iio i) τ ∧
      Order.succ (k i) < τ := by
  by_contra! hn
  exact sparse_double_aleph hd hu hg h hb he (fun i hi => hw i hi.1) hn hs
end SparseSuccessorCutsExample

section DoubleCutSupportExample
open PCF PcfProject
universe w
example (ssh : ShelahStrong.{w}) :
    ∃ (κ : Cardinal.{w}) (k : Point ℵ₁ → Cardinal.{w}) (D : Set (Point ℵ₁)),
      κ.IsSingular ∧ κ.ord.cof = ℵ₁ ∧ PcfProject.Stationary D ∧ UnrestrictedRows k D ∧
      ∀ i ∈ D ∩ StrictLimitPoints D,
        IsGreatest {τ | Possible (fun j : ↥(D ∩ Iio i) =>
          Order.succ (Order.succ (k j.val))) τ} (Order.succ (k i)) := by
  obtain ⟨κ,k,D,hκ,he,_,_,_,_,_,_,hs,hw,hc,_⟩ :=
    ssh.unrestricted_vs_supported isRegular_aleph_one aleph0_lt_aleph_one
  exact ⟨κ,k,D,hκ,he,hs,hw,hc⟩
end DoubleCutSupportExample

section FinitePcfRowsExample
open PCF PcfProject
universe w
example {I X R : Type w} {a : I → Cardinal.{w}} {S : R → Set I}
    {b : X → Cardinal.{w}} {L : R → Set X} {τ : Cardinal.{w}}
    (h : FinitePcfRows a S b L) (hr : ∀ i, (a i).IsRegular)
    (hR : ℵ₀ ≤ #R) (ha : ∀ i, #R < a i) (U : Set R)
    (hu : ∀ ν, Possible (fun x : (⋃ r ∈ U, L r) => b x.val) ν → ν ≤ τ) :
    ∀ θ, OnSupport a (⋃ r ∈ U, S r) θ → θ ≤ τ :=
  (h.upper_iff hr hR ha U).mpr hu
end FinitePcfRowsExample

section BoundedPcfCutsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ τ : Cardinal.{w}}
    (h : BoundedPcfCuts a μ) (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ i, a i < μ) (ht : Possible a τ) :
    τ ≤ pseudopower μ :=
  h.le_pp hm hr hp hb ht
end BoundedPcfCutsExample

section PcfCutClubExample
open PCF PcfProject
universe w
example {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (h : ContinuousBelow k) (hg : StrictMono k)
    {i : Point δ} (hi : Order.IsSuccLimit i) (hu : ℵ₀ < δ) (hb : δ < k i) :
    (k i).IsSingular :=
  h.singular hg hi hu hb
end PcfCutClubExample

section FiniteSelectorsExample
open PCF PcfProject
universe w
example {X R : Type w} {τ : Cardinal.{w}} {b : X → Cardinal.{w}}
    (h : Possible b τ) (hr : ∀ x, (b x).IsRegular)
    (f : Fin 2 → R → Cardinal.{w}) (hf : ∀ c r, (f c r).IsRegular)
    (hp : ∀ c r, #X < f c r) (hw : ∀ x, ∃ c r, b x = f c r) :
    ∃ c, Possible (f c) τ :=
  h.finite_profiles hr f hf hp hw
end FiniteSelectorsExample

section ExceptionalPseudopowersExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} (hκ : κ.IsSingular) (hu : ℵ₀ < κ.ord.cof)
    {k : Point κ.ord.cof → Cardinal.{w}} {S : Set (Point κ.ord.cof)}
    (hg : StrictMono k) (h : ContinuousBelow k) (hk : ∀ i, κ.ord.cof < k i)
    (hb : ∀ i, k i < κ) (ht : ∀ η < κ, ∃ i, η < k i)
    {ξ : Cardinal.{w}} (hξ : ξ < κ)
    (hpp : ∀ η, ξ < η → η < κ → η.IsSingular → pseudopower η < κ)
    (hbig : ∀ i ∈ S, Order.succ (k i) < pseudopower (k i))
    (hsel : ∀ i ∈ S ∩ StrictLimitPoints S, SelectorPcfBound k S i) :
    ¬ PcfProject.Stationary S :=
  exceptional_pp_nonstationary hκ hu hg h hk hb ht hξ (fun η he hm hn _ => hpp η he hm hn)
    hbig hsel
end ExceptionalPseudopowersExample

section StationarySuccessorTransferExample
open PCF PcfProject
universe w
example {δ μ τ : Cardinal.{w}} {K : Ideal (Point δ)} {d k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (d i).IsRegular) (hb : ∀ i, d i < μ)
    (hj : K.IsProper) (hn : IsNormalIdeal K)
    (he : ∀ ρ < μ, K.Eventually fun i => ρ < d i)
    (hw : ∀ i, d i ≤ Order.succ (Order.succ (k i)))
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame d K) (length τ)) :
    τ ≤ Order.succ (Order.succ μ) := by
  simpa only [finStep_succ, finStep_zero] using
    hn.tcf_le_finStep (n := 2) hd hu hl hm hk hc hr hb hj he
      (K.eventually_of_forall (by simpa only [finStep_succ, finStep_zero] using hw)) ht h
end StationarySuccessorTransferExample

section FiniteNormalCoverExample
open PCF PcfProject
universe w
example {δ μ : Cardinal.{w}} {S : Set (Point δ)} {d k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (d i).IsRegular) (hp : ∀ i, δ < d i) (hb : ∀ i, d i < μ)
    (he : ∀ ρ < μ, (pointNS hd hu).Eventually fun i => ρ < d i)
    (hw : ∀ i, d i ≤ Order.succ (k i)) (hs : PcfProject.Stationary S) :
    OnSupport d S (Order.succ μ) := by
  have hw' : (pointNS hd hu).Eventually fun i => d i ≤ finStep (k i) 1 :=
    (pointNS hd hu).eventually_of_forall (by simpa only [finStep_succ,finStep_zero] using hw)
  obtain ⟨j,h⟩ := stationary_finStep_hit hd hu hl hm hk hc hr hp hb he hw' hs
  have hj : j.val = 0 := by omega
  simpa only [hj,finStep_succ,finStep_zero] using h
end FiniteNormalCoverExample

section FiniteSuccessorProbesExample
open PCF PcfProject
universe w
example {μ δ : Cardinal.{w}} (hm : μ.IsSingular) (hδ : δ = μ.ord.cof)
    (k : Point δ → Cardinal.{w}) (hp : Order.succ (Order.succ μ) ≤ pseudopower μ) :
    ∃ (I : Type w) (a : I → Cardinal.{w}) (g : Fin 2 → I) (r : Fin 2 → Point δ → I),
      SuccessorProbes a μ k g r :=
  finite_successor_probes hm hδ k (by simpa only [finStep_succ,finStep_zero] using hp)
end FiniteSuccessorProbesExample

section GeneratorBandsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {B : I → Set I} {S : Set I}
    {n : ℕ} {g : Fin n → I} (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : SmoothOn a a B) (hg : StrictMono (a ∘ g))
    {j : Fin n} (hw : OnSupport a S (a (g j))) :
    ∃ i ∈ S, ∀ l < j, i ∉ B (g l) := by
  obtain ⟨i,hi,hb⟩ := hw.meets_band hr hp h hg
  exact ⟨i,hi,hb.2⟩
end GeneratorBandsExample

section SimultaneousCutsExample
open PCF PcfProject
universe w
example {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    {S : Set (Point δ)} (hs : IsCofinal S) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, ∀ ξ < k i, ∃ z ∈ S, ξ < k z ∧ k z < k i := by
  apply continuous_club_hits hd hu hg hc hb ht
  intro ξ hξ
  obtain ⟨i,hi⟩ := ht _ hξ
  obtain ⟨j,hj,hl⟩ := hs i
  exact ⟨j,hj,hi.trans_le (hg.monotone hl),hb _⟩
end SimultaneousCutsExample

section FiniteTransferExample
open PCF PcfProject
universe w
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    {k : Point μ.ord.cof → Cardinal.{w}} (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    (hp : finStep μ 2 ≤ pseudopower μ)
    (hpp : ∀ i, pseudopower (k i) ≤ finStep (k i) 2) :
    ∃ C : Set (Point μ.ord.cof), IsClub C ∧
      {τ | μ ≤ τ ∧ Possible (fun i : C => finStep (k i.val) 2) τ} = {finStep μ 2} := by
  obtain ⟨C,hC,h⟩ := finite_successor_club hm hu hg hc hb ht hp (fun i _ _ => hpp i)
  exact ⟨C,hC,(h C (Set.Subset.refl _) hC.isCofinal (1 : Fin 2)).2⟩
end FiniteTransferExample

section GeneratorRequestsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {τ : Cardinal.{w}}
    {V : Set (Section a)} (h : CutExtension V τ)
    {i j : I} (hij : i ∈ determined V j) (hj : a j = τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    a i ≤ τ := by
  obtain ⟨T,hT,_,ht⟩ := h
  exact hT.le hr (ht j (hT.fiber hr hp hj) hij)
end GeneratorRequestsExample

section FullGeneratorSystemExample
open PCF PcfProject
universe w
example {I X : Type w} {a : I → Cardinal.{w}} {δ : Cardinal.{w}} (b : X → Cardinal.{w})
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hi : #I < δ) (ha : ∀ i, δ < a i) :
    ∃ B, SmoothOn a b B ∧ ∀ x, pcfClosure a (B x) = B x := by
  obtain ⟨B,h⟩ := jech_above hr hd hu hi ha
  exact ⟨_,h.smooth b,fun x => h.closed (b x)⟩
end FullGeneratorSystemExample

section JechGeneratorsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B : Cardinal.{w} → Set I, (∀ τ, Generates a τ (B τ)) ∧
      (∀ τ, pcfClosure a (B τ) = B τ) ∧
      ∀ τ, ∀ i ∈ B τ, B (a i) ⊆ B τ := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  exact ⟨_,hB.generates,hB.closed,hB.transitive⟩
end JechGeneratorsExample

section InnerLabelsExample
open PCF PcfProject
universe w
example {I L : Type w} {a : I → Cardinal.{w}} {b : L → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (Set.range a ∩ Set.Iic #L).Finite) (hb : ∀ x, Possible a (b x)) :
    ∃ B, JechSystem a B ∧ ∀ τ x, OnSupport a (B τ) (b x) → B (b x) ⊆ B τ :=
  jech_tests_finite_initial hr hp hl hb
end InnerLabelsExample

section LocalGeneratorCompactnessExample
open PCF PcfProject
universe w
example {I L : Type w} {a : I → Cardinal.{w}} {k : L → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (S : Set I)
    (hl : (Set.range a ∩ Set.Iic #L).Finite) (hb : ∀ x, Possible a (k x))
    (hk : ∀ ν, OnSupport a S ν → ν ∈ Set.range k) :
    ∃ B, JechSystem a B ∧ ∀ (Y : Type w) (c : Y → Cardinal.{w}),
      ∃ F : Set Y, F.Finite ∧ S ∩ (⋂ y ∈ F, B (c y)) = S ∩ (⋂ y, B (c y)) := by
  obtain ⟨B,hB,h⟩ := local_generator_compactness hr hp isRegular_aleph0 S hl hb
    (fun _ hh => hk _ (hh.onSupport hr))
  refine ⟨_,hB,fun Y c => ?_⟩
  obtain ⟨F,hF,e⟩ := h Y (B ∘ c) (fun y => OuterUnion.single isRegular_aleph0 B (c y))
  exact ⟨F,Set.finite_coe_iff.mp (mk_lt_aleph0_iff.mp hF),e⟩
end LocalGeneratorCompactnessExample

section OmegaSuccessorsExample

open PCF
universe u
variable {κ : Cardinal.{u}}

/-- Thin the finite-successor tower arbitrarily while retaining
  the full pseudopower value at its limit. -/
example (hk : ℵ₀ ≤ κ)
    (he : pseudopower (omegaStep κ) = Order.succ (omegaStep κ))
    {S : Set (ULift.{u} ℕ)} (hs : ∀ n : ℕ, ∃ m ≥ n, ULift.up m ∈ S) :
    OnSupport (fun i : ULift.{u} ℕ => finStep κ (i.down+1)) S
      (Order.succ (omegaStep κ)) :=
  omegaStep_support (r := ULift.up) hk (fun i => finStep_regular hk i.down) he
    (fun _ => rfl) hs

end OmegaSuccessorsExample

section FirstSupportCutExample
open PCF PcfProject
universe w
example {δ μ τ : Cardinal.{w}} {k a : Point δ → Cardinal.{w}}
    {S : Set (Point δ)} (hr : ∀ i, (a i).IsRegular)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hm : ∀ i, k i ≤ a i)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : OnSupport a S τ) (ht : τ < μ) (hn : τ ∉ Set.range a) :
    ∃ i ∈ StrictLimitPoints S, k i ≤ τ ∧ OnSupport a (S ∩ Set.Iio i) τ := by
  rcases hw.first_cut ht hr hm hg.monotone hc he with ⟨i,_,hi⟩ | h
  · exact (hn ⟨i,hi⟩).elim
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2.1⟩
end FirstSupportCutExample

section MinimalPpTailsExample
open PCF PcfProject
universe w

/-- The two extreme completeness cutoffs and the largest strict
width have the same value already under a single pp computation. -/
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hμ : pseudopower μ = Order.succ μ) :
    ppGammaStrict μ μ ℵ₀ = ppGammaStrict μ μ μ.ord.cof := by
  have h := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  exact (ppGammaStrict_of_minimal_pp hm hμ le_rfl h hm.cof_ord_lt).trans
    (ppGammaStrict_of_minimal_pp hm hμ le_rfl le_rfl hm.cof_ord_lt).symm

/-- In particular the original ideal need not be an ultrafilter dual. -/
example {I : Type w} {a : I → Cardinal.{w}} {μ : Cardinal.{w}}
    (hm : μ.IsSingular) (hμ : pseudopower μ = Order.succ μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ) (hi : #I < μ)
    (hu : ∀ ξ < μ, ∃ i, ξ < a i) :
    HasTrueCofinality (frame a (boundedTags a hm.pos)) (length (Order.succ μ)) := by
  refine tcf_of_minimal_pp hm hμ hi hr ha ?_
    (fun ξ hξ => ⟨ξ,hξ,fun _ h => le_of_not_gt h⟩)
  rintro ⟨ξ,hξ,hb⟩
  obtain ⟨i,h⟩ := hu ξ hξ
  exact h.not_ge (hb i trivial)

end MinimalPpTailsExample

section FeedbackScaleExample
open PCF PcfProject
universe w

/-- The support is allowed to depend on the output itself. In this
example it uses one specified row rather than a fixed set of points. -/
example {I : Type w} {μ : Cardinal.{w}} {a : I → Cardinal.{w}}
    (hm : μ.IsSingular) (hμ : pseudopower μ = Order.succ μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ)
    (U : Section a → Set I) (hu : ∀ v, #(U v) < μ) :
    ∃ f : Point (Order.succ μ) → Section a, ∀ t (v : Section a),
      ∃ r : Point (Order.succ μ), ∀ x > r, ∃ ξ < μ,
        ∀ i ∈ U (f t), ξ < a i → v i < f x i := by
  letI := Cardinal.noMaxOrder (isRegular_succ hm.aleph0_le).aleph0_le
  have hs : #(PUnit.{w+1}) ≤ μ := by
    simpa using (one_lt_aleph0.le.trans hm.aleph0_le)
  obtain ⟨f,_,hf⟩ := feedback_scale hm hμ hr ha hs
    (fun f t _ => U (f t)) (fun f t _ => hu (f t)) (by
      intro t
      obtain ⟨u,htu⟩ := exists_gt t
      exact ⟨u,fun _ _ h _ => congrArg U (h htu)⟩)
  exact ⟨f,fun t => hf t PUnit.unit⟩

end FeedbackScaleExample

section CoveringHullsExample
open PCF Cardinal Set
universe w
variable {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {δ μ : Cardinal.{w}}

example (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i)
    (ht : δ ≤ μ) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, δ ≤ ν → ν < μ → Order.succ ν ∈ range a) :
    ∃ P : Set (Set (Point μ)), #P ≤ Order.cof (Section a) ∧
      ∀ S : Set (Point μ), #S ≤ δ → ∃ C ∈ P, S ⊆ C ∧ #C ≤ δ := by
  obtain ⟨P,hP,hb',h⟩ := characteristic_blocks hr hd hu hi ha ht hb hall
  refine ⟨P,hP,fun S hs => ?_⟩
  obtain ⟨C,hC,hS⟩ := h S hs
  exact ⟨C,hC,hS,hb' _ hC⟩
end CoveringHullsExample

section SmallIntervalCoverExample
open PCF Cardinal Set
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : κ < #X) (hi : #I ≤ κ)
    (h : ∀ ν, ν ∈ range a ↔ ν.IsRegular ∧ κ < ν ∧ ν < #X) :
    IsGreatest {τ | Possible a τ} (Order.cof (FixedSets X κ)) := by
  have he (i) := (h _).mp (mem_range_self i)
  refine small_interval_max hk hx hl (fun i => (he i).1) hi
    (fun i => (he i).2.1) (fun i => (he i).2.2) ?_
  intro ν hν hv
  have hlt := Order.succ_le_iff.mp hν
  exact (h _).mpr ⟨isRegular_succ (hk.trans hlt.le),hlt.trans (Order.lt_succ _),
    hx.isSuccLimit.succ_lt hv⟩
end SmallIntervalCoverExample

section SubsetPowersExample
open PCF Cardinal Set
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : (#X).IsStrongLimit)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    Cardinal.IsRegular (2 ^ #X) :=
  (small_interval_strong_limit hk hx hl ht hr hi ha hb hall).1.1
end SubsetPowersExample

section SmallIntervalPPExample
open PCF Cardinal Set
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : (#X).IsStrongLimit)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a)
    (h : pseudopower #X = Order.succ #X) :
    2 ^ #X = Order.succ #X :=
  (small_interval_pp_strong_limit hk hx hl ht hr hi ha hb hall).2.symm.trans h
end SmallIntervalPPExample

section AlephSpectrumExample
open PCF
universe w

example (hl : (ℵ_ Ordinal.omega0.{w}).IsStrongLimit) (τ : Cardinal.{w}) (hr : τ.IsRegular)
    (h₁ : ℵ_ Ordinal.omega0 < τ) (h₂ : τ ≤ 2 ^ (ℵ_ Ordinal.omega0)) :
    Represented (ℵ_ Ordinal.omega0) ℵ₀ τ :=
  (aleph_omega_spectrum hl).mpr ⟨hr,h₁,h₂⟩

end AlephSpectrumExample

section AlephIndexExample
open PCF
universe w

example : (ℵ_ Ordinal.omega0.{w}) ^ ℵ₀ <
    ℵ_ (Order.succ ((2 : Cardinal.{w}) ^ ℵ₀)).ord :=
  aleph_omega_index.2

end AlephIndexExample

section SimultaneousReduction
open PCF PcfProject
universe w₁₅
variable {I R : Type w₁₅} {a : I → Cardinal.{w₁₅}} {δ ρ τ : Cardinal.{w₁₅}}

example (hr : ∀ i, (a i).IsRegular) (ht : CompletePossible a ρ τ)
    (hm : ∀ ν, Possible a ν → ν ≤ τ) (S : R → Set I)
    (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hsr : ℵ₀ ≤ #R) (hk : #R < δ) :
    ∃ (X : Type w₁₅) (b : X → Cardinal.{w₁₅}) (L : R → Set X),
      (∀ r, (L r).Finite ∧ ∀ x ∈ L r, OnSupport a (S r) (b x)) ∧
      ∀ U : Set R, (∀ i, ∃ r ∈ U, i ∈ S r) →
        CompletePossible (fun x : (⋃ r ∈ U, L r) => b x.val) ρ τ := by
  obtain ⟨X,b,L,_,hL,hsim⟩ := simultaneous_size_reduction hr isRegular_aleph0 ht hm S
    hd hu hi ha hsr hk
  exact ⟨X,b,L,fun r => ⟨finite_coe_iff.mp (mk_lt_aleph0_iff.mp (hL r).1),fun x hx =>
    (completeOn_aleph0_iff hr).mp ((hL r).2 x hx)⟩,fun U h => (hsim U h).1⟩
end SimultaneousReduction

namespace InfinitaryCombinatorics.PCF
open Cardinal
universe u
example (h : ShelahStrong.{u}) {μ : Cardinal.{u}} (hm : ℵ₀ < μ)
    (hc : μ.ord.cof = ℵ₀) (hf : ℵ_ μ.ord = μ) :
    StrictCoverBound (Point μ) μ (Order.succ ℵ₀) 2 (Order.succ μ) :=
  h.fixed_point_single_block hm hc hf

example (h : ShelahStrong.{u}) {Y : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hY : κ < #Y) :
    CoverBound Y κ κ 2 (Order.succ #Y) :=
  h.ssh_single_block hκ hY
end InfinitaryCombinatorics.PCF

namespace InfinitaryCombinatorics
open Cardinal Set PCF
section PartitionEscapeExample
universe u v
variable {I : Type u} {J : Type v} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

/-- At the singular limit only the true cofinalities of witnesses
escaping the whole partition need a bound. -/
example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (p : I → J) (hm : μ.IsSingular) (hbelow : ∀ i, a i < μ)
    (hcut : ∀ ξ < μ, ∃ F : Finset J, ∀ i, a i ≤ ξ → p i ∈ F)
    (hs : ∀ j, HasSpectralSystem (fun i : {i // p i = j} => a i.val))
    (hpp : ppGammaStrict μ (Order.succ #I) ℵ₀ ≤ Order.succ μ) :
    ∃ B, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) B :=
  HasSpectralSystem.of_local_tail_pp hr hp p hm hbelow hcut hs hpp

end PartitionEscapeExample
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject

example (a : ℕ → Cardinal.{0}) (r : ∀ n, (a n).IsRegular)
    (p : ∀ n, ℵ₀ < a n) :
    ∃ (e : ℕ → ℕ) (η : Cardinal.{0}), StrictMono e ∧ Nonempty (TailScale (a ∘ e) (Point η)) ∧
      (∀ d : ℕ → ℕ, StrictMono d → HasTrueCofinality
        (frame (a ∘ e ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η)) := by
  have p' (n) := mk_nat.trans_lt (p n)
  obtain ⟨η,e,h⟩ := normalize_ladder r p'
  refine ⟨e,η,h.strictMono,h.scale r p',fun d hd => ?_⟩
  exact (h.tcf_on r p' (h.strictMono.comp hd)
    (by rintro _ ⟨i,rfl⟩; exact mem_range_self _)).2

section TraceConsumer
universe u
variable {A : Type u} {c : A → Cardinal.{u}} {τ θ η : Cardinal.{u}} {q : Point τ → ℕ → A}
    {x : Point τ → Cardinal.{u}} {d : Point θ → Point τ} {G C : Set A}
    {F : Finset A} {D : Set (Point θ)} {α γ δ : Point τ} {β : Point θ}

/-- Each original trace coordinate occurs in every one of θ strictly separated row blocks.
This consumer uses the output of the checked theorem rather than simply printing its signature. -/
example (h : FrechetTrace c (q ∘ d) η G C D F)
    (w : LadderWindow x d (#A) η α γ δ β) (hθ : θ.IsRegular)
    (hA : ℵ₀ ≤ #A) (hAθ : #A < θ) (hr : ∀ j, (c j).IsRegular)
    (hp : ∀ j, #A < c j) (ha : ∀ j, Possible c (x j)) (hi : ∀ j, θ < x j) :
    ∃ V : Point θ → Set (Point θ), (∀ i, #(V i) ≤ #A ∧
      IsGreatest {ρ | OnSupport x (d '' V i) ρ} η ∧
      ∀ z ∈ C, ∃ k ∈ V i, ∃ n, q (d k) n = z) ∧
      ∀ ⦃i j⦄, i < j → Disjoint (V i) (V j) := by
  obtain ⟨V,hw,hs⟩ := h.successive_window_blocks w hθ hA hAθ hr hp ha hi
  refine ⟨V,fun i => ⟨(hw i).2.1,(hw i).2.2.2,?_⟩,?_⟩
  · intro z hz
    obtain ⟨k,hk,hn⟩ := mem_iUnion₂.mp ((hw i).2.2.1.ge hz)
    obtain ⟨n,hn⟩ := hn
    exact ⟨k,hk,n,hn⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun u hu hv => (lt_irrefl (d u)) (hs hij u hu u hv)
end TraceConsumer
end InfinitaryCombinatorics.PCF
