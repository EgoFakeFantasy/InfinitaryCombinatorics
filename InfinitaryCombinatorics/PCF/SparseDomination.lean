import InfinitaryCombinatorics.PCF.UniformRows
import InfinitaryCombinatorics.PCF.StrictCovPP

/-!
# Sparse domination and one-block covering

A shared family may supply just **one** dominating function per
support and input. Directedness makes it into a single increasing
sequence with the eventual reading required by `SparseTail`.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ θ ν δ : Cardinal.{u}}

/-- The family is chosen before the support. For one support and one
section we only ask for a single member dominating modulo bounded labels. -/
def SparseDominating (a : I → Cardinal.{u}) (δ ν : Cardinal.{u}) (D : Set (Section a)) : Prop :=
  ∀ S : Set I, #S < δ → ∀ v : Section a, ∃ f ∈ D,
    ∃ ξ < ν, ∀ i ∈ S, ξ < a i → a i < ν → v i < f i

theorem SparseTail.dominating {d : Point (Order.succ ν) → Section a}
    (h : SparseTail a δ ν d) (hn : ℵ₀ ≤ ν) :
    SparseDominating a δ ν (range d) := by
  letI := Cardinal.noMaxOrder (hn.trans (Order.le_succ _))
  intro S hS v
  obtain ⟨k,hk⟩ := h S hS v
  obtain ⟨t,ht⟩ := exists_gt k
  exact ⟨_,mem_range_self t,hk _ ht⟩

/-- Strengthen one-shot domination to an increasing row without
changing the domain or demanding progressivity. -/
theorem SparseDominating.to_increasing {D : Set (Section a)}
    (h : SparseDominating a δ μ D) (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (hd : #D ≤ Order.succ μ) :
    ∃ d, SparseTail a δ μ d ∧
      ∀ s t, s < t → ∃ ξ < μ, ∀ i, ξ < a i → d s i < d t i := by
  classical
  let Z := Point (Order.succ μ)
  obtain ⟨e⟩ := (show Nonempty (D ↪ Z) from hd.trans_eq (mk_ord_toType _).symm)
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let g : Z → Section a := Function.extend e Subtype.val (fun _ => z)
  have hp := aleph0_pos.trans_le hm.aleph0_le
  let J := boundedTags a hp
  have he (ξ) (hξ : ξ < μ) : J.Eventually fun i => ξ < a i :=
    ⟨ξ,hξ,fun _ h' => le_of_not_gt h'⟩
  have hdir := strict_directed_of_tails hm hr he
  have step (t : Z) (w : ∀ s, s < t → Section a) :
      ∃ f : Section a, ∀ s : Iio t, ∃ ξ < μ, ∀ i, ξ < a i →
        w s.val s.property i < f i ∧ g s.val i < f i := by
    obtain ⟨f,hf⟩ := hdir (Iio t) (initial_small t)
      (fun s => (fun i => max (w s.val s.property i) (g s.val i) : Section a))
    refine ⟨f,fun s => ?_⟩
    obtain ⟨ξ,hξ,hb⟩ := hf s
    refine ⟨ξ,hξ,fun i hi => max_lt_iff.mp ?_⟩
    exact lt_of_not_ge fun hge => hi.not_ge (hb i (fun h' => h'.2 hge))
  let d : Z → Section a := wellFounded_lt.fix fun t w => (step t w).choose
  have grow (s t : Z) (hst : s < t) :
      ∃ ξ < μ, ∀ i, ξ < a i → d s i < d t i ∧ g s i < d t i := by
    have heq : d t = (step t (fun s _ => d s)).choose := WellFounded.fix_eq _ _ _
    rw [heq]
    exact (step t (fun s _ => d s)).choose_spec ⟨s,hst⟩
  refine ⟨d,?_,fun s t hst => ?_⟩
  · intro S hS v
    obtain ⟨f,hf,ξ,hξ,hg⟩ := h S hS v
    refine ⟨e ⟨f,hf⟩,fun t ht => ?_⟩
    obtain ⟨ρ,hρ,hb⟩ := grow _ _ ht
    have eq : g (e ⟨f,hf⟩) = f := e.injective.extend_apply _ _ _
    rw [eq] at hb
    exact ⟨max ξ ρ,max_lt hξ hρ,fun i hi ha hs =>
      (hg _ hi (max_lt_iff.mp ha).1 hs).trans (hb _ (max_lt_iff.mp ha).2).2⟩
  obtain ⟨ρ,hρ,hb⟩ := grow _ _ hst
  exact ⟨ρ,hρ,fun i hi => (hb _ hi).1⟩

/-- A true one-block cover suffices; the block sizes may be cofinal
in μ. Use the size of the selected block as the exceptional threshold. -/
theorem StrictCoverBound.sparse_dominating
    (h : StrictCoverBound (Point μ) μ δ 2 (Order.succ μ))
    (hm : ℵ₀ ≤ μ) (hr : ∀ i, (a i).IsRegular) :
    ∃ D : Set (Section a), #D ≤ Order.succ μ ∧ SparseDominating a δ μ D := by
  classical
  obtain ⟨P,hp,hs,hcov⟩ := h
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let R := {i | a i < μ}
  have emb (i : R) : Nonempty (Point (a i.val) ↪ Point μ) :=
    ((mk_ord_toType _).trans_lt i.property).le.trans_eq (mk_ord_toType _).symm
  let e (i : R) := Classical.choice (emb i)
  have bound (C : P) (i : R) : ∃ x : Point (a i.val),
      #C.val < a i.val → ∀ y, e i y ∈ C.val → y < x := by
    by_cases ht : #C.val < a i.val
    · obtain ⟨x,hx⟩ := strict_bound (hr i.val)
        ((mk_preimage_of_injective (e i) _ (e i).injective).trans_lt ht) Subtype.val
      exact ⟨x,fun _ y hy => hx ⟨y,hy⟩⟩
    exact ⟨z i.val,fun h' => (ht h').elim⟩
  choose f hf using bound
  let g (C : P) : Section a := fun i => if hi : i ∈ R then f C ⟨i,hi⟩ else z i
  refine ⟨insert z (range g),mk_insert_le.trans ((add_le_add (mk_range_le.trans hp)
    (le_refl 1)).trans_eq (add_one_eq (hm.trans (Order.le_succ _)))),fun S hS v => ?_⟩
  let Q := {i : R | i.val ∈ S}
  by_cases hQ : Q.Nonempty
  · let Y (i : Q) := e i.val (v i.val.val)
    have hy : #(range Y) < δ := mk_range_le.trans_lt
      ((mk_preimage_of_injective (Subtype.val : R → I) S Subtype.val_injective).trans_lt hS)
    letI : Nonempty Q := nonempty_coe_sort.mpr hQ
    obtain ⟨C,hC,he⟩ := single_block (range_nonempty Y) (hcov _ hy)
    refine ⟨_,Or.inr (mem_range_self (⟨C,hC⟩ : P)),_,hs C hC,?_⟩
    intro i hi hlt hi'
    have hm' : i ∈ R := hi'
    simp only [g,dif_pos hm']
    exact hf ⟨C,hC⟩ ⟨i,hm'⟩ hlt (v i) (he (mem_range_self (⟨⟨i,hm'⟩,hi⟩ : Q)))
  exact ⟨z,mem_insert _ _,0,aleph0_pos.trans_le hm,fun i hi _ hi' =>
    (hQ ⟨⟨i,hi'⟩,hi⟩).elim⟩

/-- Exact residual test at a singular base after the smaller single-block
coverings have been supplied. The lower covers may use variable block
sizes; the conclusion returns to blocks of size at most θ. -/
theorem sparse_domination_iff [Nonempty I] (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hsmall : ∀ ν < μ, ν.IsSingular → ν.ord.cof ≤ θ → Order.succ θ < ν →
      StrictCoverBound (Point ν) ν (Order.succ θ) 2 (Order.succ ν)) :
    (∃ D : Set (Section a), #D ≤ Order.succ μ ∧ SparseDominating a (Order.succ θ) μ D) ↔
      CoverBound (Point μ) θ θ 2 (Order.succ μ) := by
  constructor
  · rintro ⟨D,hD,h⟩
    refine cover_of_sparse_tails hr ht ha hb hall ?_
    intro ν hν hs hc hu
    rcases hν.eq_or_lt with rfl | hlt
    · obtain ⟨d,hd,_⟩ := h.to_increasing hm hr hD
      exact ⟨d,hd⟩
    obtain ⟨E,he,hh⟩ := (hsmall ν hlt hs hc hu).sparse_dominating hs.aleph0_le hr
    obtain ⟨d,hd,_⟩ := hh.to_increasing hs hr he
    exact ⟨d,hd⟩
  intro h
  obtain ⟨P,hP,hb',he⟩ := strictCoverBound_succ_iff.mpr h
  have hc : StrictCoverBound (Point μ) μ (Order.succ θ) 2 (Order.succ μ) :=
    ⟨P,hP,fun C hC => (Order.lt_succ_iff.mp (hb' C hC)).trans_lt hx,he⟩
  exact hc.sparse_dominating hm.aleph0_le hr

end InfinitaryCombinatorics.PCF
