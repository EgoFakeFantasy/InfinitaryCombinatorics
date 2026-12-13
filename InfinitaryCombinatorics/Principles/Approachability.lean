import InfinitaryCombinatorics.PCF.Reflection

/-! The approachability ideal on a well order with small initial segments.
We retain the possibility that the whole order belongs to the ideal,
exactly the approachability property used by the scale theorems. -/
namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

def ApproachabilitySmall (s : Set X) :=
  ∃ A : X → Set X, (∀ x, BddAbove (A x)) ∧ ∃ D, IsClub D ∧
    ∀ δ ∈ D, δ ∈ s → Approachable A δ

theorem ApproachabilitySmall.mono {s t : Set X} (h : ApproachabilitySmall s)
    (e : t ⊆ s) : ApproachabilitySmall t := by
  obtain ⟨A,ha,D,hd,he⟩ := h
  exact ⟨A,ha,D,hd,fun δ hδ hm => he δ hδ (e hm)⟩

theorem approachabilitySmall_of_ns (s : Set X) (h : PcfProject.Nonstationary s) :
    ApproachabilitySmall s := by
  obtain ⟨D,hd,hs⟩ := h
  exact ⟨fun _ => ∅,fun x => ⟨x,by simp⟩,D,hd,fun δ hδ he => (hs δ hδ he).elim⟩

variable [Infinite X] [NoMaxOrder X] (hc : ℵ₀ < Order.cof X)
  (hi : ∀ x : X, #(Iic x) < Order.cof X)

include hc hi in
theorem approachability_diagonal (f : X → Set X) (hf : ∀ i, ApproachabilitySmall (f i)) :
    ApproachabilitySmall {δ | ∃ i < δ, δ ∈ f i} := by
  choose A ha D hd hguess using hf
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(X × X) = #X from
    by rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk X)])
  let B (x : X) := A (e.symm x).1 (e.symm x).2
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc.ne'
    (alpha := X) (fun x => by simpa using hi x)
  choose up hup using fun i : X => exists_gt i
  have close := diag (fun i => PcfProject.DiagonalInter (fun y => Ici (up (e (i,y)))))
    (fun i => diag _ (fun y => PcfProject.isClub_Ici _))
  refine ⟨B,fun _ => ha _ _,_,(diag D hd).inter hc.ne' close,?_⟩
  rintro δ ⟨hδ,he⟩ ⟨i,hi',hm⟩
  obtain ⟨c,hc',hlim,ht,hcode⟩ := hguess i δ (hδ i hi') hm
  refine ⟨c,hc',hlim,ht,fun y hy => ?_⟩
  obtain ⟨t,hlt,eq⟩ := hcode y hy
  exact ⟨e (i,t),(hup _).trans_le (he i hi' t hlt),by simpa [B] using eq⟩

include hc hi in
theorem approachability_union {ι : Type u} (hι : #ι < Order.cof X)
    (f : ι → Set X) (hf : ∀ i, ApproachabilitySmall (f i)) :
    ApproachabilitySmall (⋃ i, f i) := by
  classical
  obtain ⟨e⟩ := (show Nonempty (ι ↪ X) from hι.le.trans (Order.cof_le_cardinalMk _))
  have hn : ¬ IsCofinal (range e) := fun h =>
    hι.not_ge ((Order.cof_le h).trans mk_range_le)
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  let g (x : X) := if h : ∃ i, e i = x then f h.choose else ∅
  have hg (x) : ApproachabilitySmall (g x) := by
    unfold g
    split
    · exact hf _
    · exact approachabilitySmall_of_ns _ ⟨Ici z,PcfProject.isClub_Ici _,fun _ _ => id⟩
  obtain ⟨A,ha,C,hC,hg'⟩ := approachability_diagonal hc hi g hg
  refine ⟨A,ha,_,hC.inter hc.ne' (PcfProject.isClub_Ici z),?_⟩
  rintro δ ⟨hδ,hl⟩ h
  obtain ⟨i,hm⟩ := mem_iUnion.mp h
  refine hg' δ hδ ⟨e i,(hz _ (mem_range_self i)).trans_le hl,?_⟩
  have he : ∃ j, e j = e i := ⟨i,rfl⟩
  rwa [show g (e i) = f i by unfold g; rw [dif_pos he,e.injective he.choose_spec]]

def approachabilityIdeal : SetIdeal X where
  Small s := ApproachabilitySmall {x | s x}
  empty_small := approachabilitySmall_of_ns ∅ (by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨Ici x,PcfProject.isClub_Ici _,fun _ _ => id⟩)
  subset_small h e := h.mono (fun x => e x)
  union_small := by
    intro s t hs ht
    let A : Set (Set X) := {{x | s x},{x | t x}}
    have hA : A.Finite := (finite_singleton _).insert _
    have h (a : A) : ApproachabilitySmall a.val := by
      rcases mem_insert_iff.mp a.property with ha|ha
      · rw [ha]; exact hs
      · rw [mem_singleton_iff.mp ha]; exact ht
    apply (approachability_union hc hi ((lt_aleph0_iff_finite.mpr hA.to_subtype).trans hc)
      (fun a : A => a.val) h).mono
    intro x hx
    rcases hx with he|he
    · exact mem_iUnion.mpr ⟨⟨_,mem_insert _ _⟩,he⟩
    · exact mem_iUnion.mpr ⟨⟨_,mem_insert_of_mem _ (mem_singleton _)⟩,he⟩

theorem approachability_normal : SetIdeal.Normal (approachabilityIdeal hc hi) :=
  approachability_diagonal hc hi

theorem approachability_complete :
    SetIdeal.CompleteBelow (approachabilityIdeal hc hi) (Order.cof X) :=
  fun _ h => approachability_union hc hi h

theorem approachability_iff_improper :
    Approachability X ↔ ¬ (approachabilityIdeal hc hi).IsProper := by
  change Approachability X ↔ ¬¬ ApproachabilitySmall (Set.univ : Set X)
  simp [ApproachabilitySmall,Approachability]

end InfinitaryCombinatorics.PCF
