import InfinitaryCombinatorics.PCF.FixedUniversality

/-!
# Simultaneous scales on prescribed supports

The supports are chosen before the sequence. SSH provides a scale
for every unbounded small support modulo bounded labels; those
scales can be synchronized on the original product. Failure of
full universality must evade any such catalogue in a single quotient.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ δ : Cardinal.{u}} {P : Set (Set I)}

namespace ShelahStrong
variable (h : ShelahStrong.{u})
include h

/-- Lift the scale on one support to a cofinal family on all ideals
concentrating there and seeing the labels approach μ. -/
theorem uniform_on_support (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, a i < μ) {S : Set I} (hs : #S < μ) :
    ∃ d : Point (Order.succ μ) → Section a, ∀ J : Ideal I,
      (∀ ξ < μ, J.Eventually fun i => ξ < a i) → J.Eventually (· ∈ S) →
      (frame a J).IsCofinalFamily d := by
  classical
  let b (i : S) := a i.val
  let L := boundedTags b (aleph0_pos.trans_le hm.aleph0_le)
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  have zero : 0 < (Order.succ μ).ord := (isRegular_succ hm.aleph0_le).ord_pos
  by_cases hp : L.IsProper
  · have he (ξ) (hξ : ξ < μ) : L.Eventually fun i => ξ < b i :=
      ⟨ξ,hξ,fun _ h' => le_of_not_gt h'⟩
    obtain ⟨s⟩ := (h.tcf_of_tails hm hs (fun i => hr i.val) (fun i => ha i.val) hp he).hasScaleWitness
    let d (x : Point (Order.succ μ)) (i : I) : Point (a i) :=
      if hi : i ∈ S then s.seq x ⟨i,hi⟩ else z i
    refine ⟨d,fun J ht hS v => ?_⟩
    change Section a at v
    obtain ⟨x,ξ,hξ,hb⟩ := s.cofinal (fun i => v i.val)
    refine ⟨x,J.eventually_mono (J.eventually_and hS (ht _ hξ)) ?_⟩
    rintro i ⟨hi,hl⟩
    change v i ≤ d x i
    change i ∈ S at hi
    rw [show d x i = s.seq x (⟨i,hi⟩ : S) by unfold d; rw [dif_pos hi]]
    exact le_of_not_gt fun h' => hl.not_ge (hb ⟨i,hi⟩ h'.not_ge)
  have hh : L.Small (fun _ => True) := not_not.mp hp
  obtain ⟨ξ,hξ,hb⟩ := hh
  refine ⟨fun _ => z,fun J ht hS v => ⟨Ordinal.ToType.mk ⟨0,zero⟩,
    J.eventually_mono (J.eventually_and hS (ht _ hξ)) ?_⟩⟩
  exact fun i hi => (hi.2.not_ge (hb ⟨i,hi.1⟩ trivial)).elim

/-- One increasing sequence for the entire catalogue, including
overlapping supports and catalogues with nonuniform support sizes. -/
theorem uniform_catalogue (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, a i < μ) (hp : #P ≤ Order.succ μ) (hs : ∀ S ∈ P, #S < μ) :
    ∃ d : Point (Order.succ μ) → Section a,
      (∀ s t, s < t → ∃ ξ < μ, ∀ i, ξ < a i → d s i < d t i) ∧
      ∀ J : Ideal I, (∀ ξ < μ, J.Eventually fun i => ξ < a i) →
        (∃ S ∈ P, J.Eventually (· ∈ S)) → (frame a J).IsCofinalFamily d := by
  classical
  let X := Point (Order.succ μ)
  have hx : #X = Order.succ μ := mk_ord_toType _
  have hle : #(P × X) ≤ #X := by
    rw [mk_prod,lift_id,lift_id,hx]
    exact (mul_le_mul' hp le_rfl).trans_eq (mul_eq_self (hm.aleph0_le.trans (Order.le_succ _)))
  obtain ⟨e⟩ := (show Nonempty ((P × X) ↪ X) from hle)
  choose f hf using fun S : P => h.uniform_on_support hm hr ha (hs _ S.property)
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let g : X → Section a := Function.extend e (fun p => f p.1 p.2) (fun _ => z)
  let L := boundedTags a (aleph0_pos.trans_le hm.aleph0_le)
  have he (ξ) (hξ : ξ < μ) : L.Eventually fun i => ξ < a i :=
    ⟨ξ,hξ,fun _ h' => le_of_not_gt h'⟩
  obtain ⟨d⟩ := pointwiseStrictDominatingSequence_of_directedBelow (isRegular_succ hm.aleph0_le)
    (strict_directed_of_tails hm hr he) g
  refine ⟨d.seq,fun s t hst => ?_,?_⟩
  · obtain ⟨ξ,hξ,hb⟩ := d.increasing hst
    exact ⟨ξ,hξ,fun i hi => lt_of_not_ge fun h' => hi.not_ge (hb i (fun e' => e'.2 h'))⟩
  rintro J ht ⟨S,hS,heS⟩ v
  let A : P := ⟨S,hS⟩
  obtain ⟨x,hx⟩ := hf A J ht heS v
  let y := e (A,x)
  have eq : g y = f A x := e.injective.extend_apply _ _ _
  obtain ⟨ξ,hξ,hb⟩ := d.dominates y
  refine ⟨y,(frame a J).eventuallyLe_trans (y := g y) ?_ ?_⟩
  · rwa [eq]
  refine J.eventually_mono (ht _ hξ) fun i hi => ?_
  exact by_contra fun h' => hi.not_ge (hb i fun hh => h' hh.1)

/-- If no simultaneous family exists, a *single* sparse ultrafilter
ignores every prescribed support and admits a strict upper bound
for the entire prescribed family. -/
theorem sparse_escape (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, a i < μ) (hp : #P ≤ Order.succ μ) (hs : ∀ S ∈ P, #S < μ)
    {D : Set (Section a)} (hD : #D ≤ Order.succ μ)
    (hn : ¬ ∃ d : Point (Order.succ μ) → Section a, SparseUniversal a δ μ d) :
    ∃ U : Ideal I, U.IsUltrafilterDual ∧ (∀ ξ < μ, U.Eventually fun i => ξ < a i) ∧
      (∃ S : Set I, #S < δ ∧ U.Eventually (· ∈ S)) ∧ (∀ S ∈ P, U.Small (· ∈ S)) ∧
      ∃ g : Section a, ∀ f ∈ D, U.Eventually fun i => f i < g i := by
  classical
  obtain ⟨d,_,hd⟩ := h.uniform_catalogue hm hr ha hp hs
  let E := D ∪ range d
  have he : #E ≤ #(Point (Order.succ μ)) := by
    rw [mk_ord_toType]
    exact (mk_union_le _ _).trans ((add_le_add hD (mk_range_le.trans_eq (mk_ord_toType _))).trans_eq
      (add_eq_self (hm.aleph0_le.trans (Order.le_succ _))))
  obtain ⟨e⟩ := (show Nonempty (E ↪ Point (Order.succ μ)) from he)
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let b : Point (Order.succ μ) → Section a := Function.extend e Subtype.val (fun _ => z)
  have hno : ¬ SparseUniversal a δ μ b := fun hh => hn ⟨b,hh⟩
  unfold SparseUniversal ReducedProductFrame.IsCofinalFamily at hno
  push Not at hno
  obtain ⟨U,hu,ht,hS,v,hv⟩ := hno
  change Section a at v
  have lt (f) (hf : f ∈ E) : (frame a U).eventuallyPointwiseLt f v := by
    have eq : b (e ⟨f,hf⟩) = f := e.injective.extend_apply _ _ _
    exact ultra_strict hu (by rw [← eq]; exact hv _)
  refine ⟨U,hu,ht,hS,fun S hs => ?_,v,fun f hf => ?_⟩
  · apply (hu.small_iff_not_eventually _).mpr
    intro hE
    exact not_cofinal_of_bound hu (hd U ht ⟨S,hs,hE⟩) (g := v)
      (fun x => lt _ (Or.inr (mem_range_self x)))
  exact U.eventually_mono (lt f (Or.inl hf)) fun _ hi => lt_of_not_ge hi.2

end ShelahStrong

end InfinitaryCombinatorics.PCF
