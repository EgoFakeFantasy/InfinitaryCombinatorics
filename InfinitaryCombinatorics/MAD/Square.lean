import InfinitaryCombinatorics.MAD.Extension
import InfinitaryCombinatorics.Principles.SquareReflection
import InfinitaryCombinatorics.Principles.OmegaLadders

/-! Nonreflecting ladder systems inside MAD families. The underlying set is
the successor well-order. The members selected by the ladders are countable. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X]

theorem LadderAt.inter_finite {x y : X} {f g : ℕ → X} (hf : LadderAt f x)
    (hg : LadderAt g y) (hne : x ≠ y) : (range f ∩ range g).Finite := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [inter_comm]
    exact (hg.initial_finite h).subset (inter_subset_inter_right _ hf.club.1)
  · exact (hf.initial_finite h).subset (inter_subset_inter_right _ hg.club.1)

theorem mad_of_stationary_ladders [Nonempty X] [NoMaxOrder X] {T : Set X}
    (ht : Stationary T) {f : T → ℕ → X} (hf : ∀ x, LadderAt (f x) x.val) :
    ∃ M, MAD M ∧ ∀ x, range (f x) ∈ M := by
  let L (x : T) := range (f x)
  have hi (x : T) : (L x).Infinite := infinite_range_of_injective (hf x).1.injective
  have hd {x y : T} (hne : x ≠ y) : (L x ∩ L y).Finite :=
    (hf x).inter_finite (hf y) fun h => hne (Subtype.ext h)
  have hinj : Function.Injective L := by
    intro x y he
    by_contra hn
    exact hi y (by simpa only [he,inter_self] using hd hn)
  have ht' : T.Infinite := by
    intro h
    obtain ⟨a,ha⟩ := h.bddAbove
    obtain ⟨b,hb⟩ := exists_gt a
    obtain ⟨c,hc,hbc⟩ := PcfProject.stationary_isCofinal ht b
    exact (hb.trans_le hbc).not_ge (ha hc)
  letI : Infinite T := ht'.to_subtype
  have hA : R0.AlmostDisjoint (range L) := by
    refine ⟨infinite_range_of_injective hinj,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact hi x
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
      exact hd (fun he => hne (congrArg L he))
  obtain ⟨M,hM,hm⟩ := MADTheory.exists_mad_extension hA
  exact ⟨M,hm,fun x => hM (mem_range_self (f := L) x)⟩

/-- Coherence supplies nonreflection. The extension uses only the ladder
property, so it remains available independently of square. -/
theorem CoherentClubs.ladder_mad [WellFoundedLT X] [Nonempty X] [NoMaxOrder X]
    {κ : Cardinal.{u}} {C : X → Set X} (hc : CoherentClubs C)
    (hk : ℵ₀ ≤ κ) (hcf : κ < Order.cof X)
    (hb : ∀ x ∈ PcfProject.StrictLimitPoints univ, typeLT (C x) ≤ κ.ord) :
    ∃ T : Set X, Stationary T ∧ Nonreflecting T ∧
      ∃ M, MAD M ∧ ∀ x ∈ T, ∃ f, LadderAt f x ∧ range f ⊆ C x ∧ range f ∈ M := by
  obtain ⟨T,ht,hs,hn,hl,_⟩ := hc.thin hk hcf hb (omegaPoints_stationary (hk.trans_lt hcf))
  have step (x : T) : ∃ f, LadderAt f x.val ∧ range f ⊆ C x.val := by
    obtain ⟨g,hg⟩ := ht x.property
    refine ladder_inside (hc.1 x.val (hl x.property)).2.1 (fun n => ⟨g n,hg.2.1 n⟩) ?_
    intro y hy
    obtain ⟨n,h⟩ := hg.2.2 y hy
    exact ⟨n,h.le⟩
  choose f hf hsub using step
  obtain ⟨M,hm,hmem⟩ := mad_of_stationary_ladders hs hf
  exact ⟨T,hs,hn,M,hm,fun x hx => ⟨_,hf ⟨x,hx⟩,hsub _,hmem _⟩⟩

theorem JensenSquare.ladder_mad {κ : Cardinal.{u}} (h : JensenSquare κ) (hk : ℵ₀ ≤ κ) :
    ∃ T : Set (Order.succ κ).ord.ToType, Stationary T ∧ Nonreflecting T ∧
      ∃ M, MAD M ∧ ∀ x ∈ T, ∃ f, LadderAt f x ∧ range f ∈ M := by
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  letI : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
  obtain ⟨C,hc,hb⟩ := h
  have hcf : κ < Order.cof (Order.succ κ).ord.ToType := by
    rw [← Ordinal.cof_type,type_toType,(isRegular_succ hk).cof_ord]
    exact Order.lt_succ _
  obtain ⟨T,ht,hn,M,hm,hf⟩ := hc.ladder_mad hk hcf hb
  refine ⟨T,ht,hn,M,hm,fun x hx => ?_⟩
  obtain ⟨f,hf',_,hmem⟩ := hf x hx
  exact ⟨f,hf',hmem⟩

end InfinitaryCombinatorics
