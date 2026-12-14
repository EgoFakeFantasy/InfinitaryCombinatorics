import InfinitaryCombinatorics.PCF.SmallIntervalCover

/-!
# Single-block cover calculus

Two different reductions for the single-block covering formula in
Shelah, Sh:420, Theorem 6.3(1). One may shrink the size of each
block by a local cover, or amalgamate several blocks using a
single-block cover on their indices. Neither deduction assumes SSH.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {X : Type u} {κ θ σ ρ μ M L : Cardinal.{u}}

/-- Regard a one-block cover of a subtype as a family of subsets
of the ambient space. -/
theorem CoverBound.within {C : Set X} (h : CoverBound C κ κ 2 M) (hk : ℵ₀ ≤ κ)
    (hc : κ ≤ #C) :
    ∃ R : Set (Set X), #R ≤ M ∧ (∀ D ∈ R, #D ≤ κ) ∧
      ∀ S ⊆ C, #S ≤ κ → ∃ D ∈ R, S ⊆ D := by
  obtain ⟨P,hP,hb,hs⟩ := (cover_iff_blocks hk hc).mp h
  refine ⟨Set.image Subtype.val '' P,mk_image_le.trans hP,?_,?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact mk_image_le.trans (hb _ hD)
  intro S hS h'
  obtain ⟨D,hD,hd⟩ := hs (Subtype.val ⁻¹' S)
    ((mk_preimage_of_injective _ S Subtype.val_injective).trans h')
  exact ⟨_,mem_image_of_mem _ hD,fun x hx => ⟨⟨x,hS hx⟩,hd hx,rfl⟩⟩

/-- Blocks already below the requested size require no refinement. -/
theorem local_blocks {C : Set X} (hm : 1 ≤ M) (hk : ℵ₀ ≤ κ)
    (h : κ < #C → CoverBound C κ κ 2 M) :
    ∃ R : Set (Set X), #R ≤ M ∧ (∀ D ∈ R, #D ≤ κ) ∧
      ∀ S ⊆ C, #S ≤ κ → ∃ D ∈ R, S ⊆ D := by
  rcases le_or_gt #C κ with hl | hl
  · exact ⟨{C},by simpa using hm,by simpa using hl,fun _ hs _ => ⟨C,mem_singleton _,hs⟩⟩
  exact (h hl).within hk hl.le

/-- Shrink both the block size and the target size. In applications
the local bounds are available by induction on the ambient cardinal. -/
theorem CoverBound.shrink (h : CoverBound X θ θ 2 M)
    (hk : ℵ₀ ≤ κ) (ht : κ ≤ θ) (hx : θ ≤ #X) (hm : ℵ₀ ≤ M)
    (hl : ∀ C : Set X, κ < #C → #C ≤ θ → CoverBound C κ κ 2 M) :
    CoverBound X κ κ 2 M := by
  obtain ⟨P,hP,hb,hs⟩ := (cover_iff_blocks (hk.trans ht) hx).mp h
  refine blocks_refine hm hP (fun S hS => hs S (hS.trans ht)) ?_
  intro C hC
  exact local_blocks (one_lt_aleph0.le.trans hm) hk (fun h' => hl C h' (hb C hC))

/-- The high-cofinality step uses only initial segments; it does
not pay for any singular base of the same size. -/
theorem cover_of_high_cof (hk : ℵ₀ ≤ κ) (hx : κ < (#X).ord.cof) (hm : #X ≤ M)
    (h : ∀ C : Set (Point #X), κ < #C → #C < #X → CoverBound C κ κ 2 M) :
    CoverBound X κ κ 2 M := by
  suffices CoverBound (Point #X) κ κ 2 M from this.pullback (mk_ord_toType #X).ge
  have hm' := hk.trans (hx.le.trans (((Ordinal.cof_le_card _).trans_eq (card_ord _)).trans hm))
  refine blocks_refine hm' (P := range (Iio (α := Point #X)))
    (mk_range_le.trans ((mk_ord_toType _).trans_le hm)) ?_ ?_
  · intro S hS
    by_contra hn
    have hco : IsCofinal S := by
      intro x
      by_contra hn'
      apply hn
      exact ⟨_,mem_range_self x,fun y hy => lt_of_not_ge (fun he => hn' ⟨y,hy,he⟩)⟩
    exact hx.not_ge ((Ordinal.cof_toType _).symm.trans_le ((Order.cof_le hco).trans hS))
  rintro _ ⟨x,rfl⟩
  exact local_blocks (one_lt_aleph0.le.trans hm') hk (fun h' => h _ h' (initial_small x))

theorem CoverBound.enlarge (h : CoverBound X κ θ σ M) (hl : M ≤ L) :
    CoverBound X κ θ σ L := by
  obtain ⟨P,hP,hb,hs⟩ := h
  exact ⟨P,hP.trans hl,hb,hs⟩

/-- It suffices to have a small cover for the sets of indices of
the blocks used to cover a target, even if the target is larger. -/
theorem CoverBound.bundle (h : CoverBound X κ θ σ M) (hk : ℵ₀ ≤ κ)
    (hs : σ ≤ Order.succ ρ)
    (hc : CoverBound (Point M) κ ρ 2 L) :
    CoverBound X κ θ 2 L := by
  classical
  obtain ⟨P,hP,hb,ht⟩ := h
  obtain ⟨Q,hQ,hq,hf⟩ := hc.pullback (hP.trans_eq (mk_ord_toType _).symm)
  let B (D : Set P) := ⋃ c : D, c.val.val
  refine ⟨B '' Q,mk_image_le.trans hQ,?_,fun S hS => ?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact union_size hk (hq D hD) (fun c => hb _ c.val.property)
  obtain ⟨F,hF,hl,he⟩ := ht S hS
  by_cases hem : S.Nonempty
  · let R : Set P := Subtype.val ⁻¹' F
    have hR : #R ≤ ρ := (mk_preimage_of_injective _ F Subtype.val_injective).trans
      (Order.lt_succ_iff.mp (hl.trans_le hs))
    obtain ⟨x,hx⟩ := hem
    obtain ⟨D,hD,_⟩ := mem_sUnion.mp (he hx)
    have hn : R.Nonempty := ⟨⟨D,hF hD⟩,hD⟩
    obtain ⟨T,hT,ht'⟩ := single_block hn (hf R hR)
    refine ⟨{B T},singleton_subset_iff.mpr (mem_image_of_mem _ hT),by simp,?_⟩
    rw [sUnion_singleton]
    intro y hy
    obtain ⟨U,hU,hy'⟩ := mem_sUnion.mp (he hy)
    exact mem_iUnion.mpr ⟨⟨⟨U,hF hU⟩,ht' hU⟩,hy'⟩
  exact ⟨∅,empty_subset _,by simp,fun y hy => (hem ⟨y,hy⟩).elim⟩

/-- Lift a one-block cover from a set of size μ to one of size μ⁺
without changing a budget already at least μ⁺. -/
theorem CoverBound.to_successor (h : CoverBound X κ κ 2 M) (hk : ℵ₀ ≤ κ)
    (hl : κ ≤ #X) (hm : Order.succ #X ≤ M) :
    CoverBound (Point (Order.succ #X)) κ κ 2 M := by
  have he : #(Point (Order.succ #X)) = Order.succ #X := mk_ord_toType _
  apply cover_of_high_cof hk _ (he.trans_le hm)
  · intro C _ hC
    exact h.pullback (Order.lt_succ_iff.mp (hC.trans_eq he))
  rw [he,(isRegular_succ (hk.trans hl)).cof_ord]
  exact hl.trans_lt (Order.lt_succ _)

/-- To amalgamate countably many blocks, a cover of countable targets
on the original space is sufficient even for successor-sized families. -/
theorem CoverBound.bundle_countable (h : CoverBound X κ θ ℵ₁ (Order.succ #X))
    (hk : ℵ₀ ≤ κ) (hl : κ ≤ #X)
    (hc : CoverBound X ℵ₀ ℵ₀ 2 (Order.succ #X)) :
    CoverBound X κ θ 2 (Order.succ #X) := by
  obtain ⟨P,hP,hb,ht⟩ := hc.to_successor le_rfl (hk.trans hl) le_rfl
  exact h.bundle (ρ := ℵ₀) hk (by simp) ⟨P,hP,fun C hC => (hb C hC).trans hk,ht⟩

end InfinitaryCombinatorics.PCF
