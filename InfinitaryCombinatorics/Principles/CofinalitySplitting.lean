import InfinitaryCombinatorics.Principles.Splitting
import InfinitaryCombinatorics.Principles.ClubGuessing

/-!
# Splitting stationary sets of bounded cofinality

A column at δ lists a cofinal subset below δ. For every bound α, choose
a coordinate crossing α stationarily often, then press its value down.
One fixed coordinate has cofinally many stationary fibres. In particular
the ambient regular cardinal need not be a successor.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF
universe u

namespace Stationary

/-- A matrix with few rows and cofinal columns has a single row with
cofinally many stationary fibres. Entries not used by the column may
take arbitrary values. -/
theorem cofinal_stationary_fibers {X I : Type u} [LinearOrder X] [WellFoundedLT X]
    [NoMaxOrder X] [Nonempty I] (hc : Order.cof X ≠ ℵ₀)
    (small : ∀ x : X, #(Iic x) < Order.cof X)
    {S : Set X} (hs : Stationary S) (hi : #I < Order.cof X)
    (f : I → X → X) (cross : ∀ δ ∈ S, ∀ a < δ, ∃ i, a ≤ f i δ ∧ f i δ < δ) :
    ∃ i, IsCofinal {b | Stationary {δ ∈ S | f i δ = b}} := by
  classical
  let A (i) := {b | Stationary {δ ∈ S | f i δ = b}}
  suffices IsCofinal (⋃ i, A i) from isCofinal_of_isCofinal_iUnion this hi
  intro a
  obtain ⟨t,hat⟩ := exists_gt a
  have ht := hs.inter_club (PcfProject.isClub_Ici t) hc
  choose! r hr using fun δ (hδ : δ ∈ S ∩ Ici t) =>
    cross δ hδ.1 a (hat.trans_le hδ.2)
  obtain ⟨i,hs'⟩ := stationary_fiber hc ht r hi
  have step (δ) (hδ : δ ∈ {x ∈ S ∩ Ici t | r x = i}) :
      a ≤ f i δ ∧ f i δ < δ := by
    rw [← hδ.2]
    exact hr δ hδ.1
  obtain ⟨b,hb⟩ := press_down hc small hs' (f := f i) (fun δ hδ => (step δ hδ).2)
  obtain ⟨δ,⟨hδ,he⟩,_⟩ := hb univ IsClub.univ
  exact ⟨b,mem_iUnion_of_mem i (show b ∈ A i from
    hb.mono (fun _ h => ⟨h.1.1.1,h.2⟩)),(step δ hδ).1.trans_eq he⟩

/-- Split S into τ stationary pieces whenever cofinalities on S have
a common bound κ < τ. The case κ = ℵ₀ also covers τ = ℵ₁. -/
theorem split_bounded_cofinality {κ τ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (ht : τ.IsRegular) (hkt : κ < τ) {S : Set (Point τ)} (hs : Stationary S)
    (hc : ∀ δ ∈ S, Order.cof (Iio δ) ≤ κ) :
    ∃ p, StationaryPartition S p := by
  classical
  let X := Point τ
  let I := Point κ
  have : Nonempty X := point_nonempty ht
  have : NoMaxOrder X := Cardinal.noMaxOrder ht.aleph0_le
  have : Nonempty I := mk_ne_zero_iff.mp
    ((aleph0_pos.trans_le hk).trans_eq (mk_ord_toType κ).symm).ne'
  have co : Order.cof X = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  have small (x : X) : #(Iic x) < Order.cof X :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)
  have column (δ : X) (hδ : δ ∈ S) :
      ∃ g : I → X, ∀ a < δ, ∃ i, a ≤ g i ∧ g i < δ := by
    obtain ⟨U,hU,hu⟩ := Order.exists_cof_eq (Iio δ)
    obtain ⟨e⟩ := (show Nonempty (U ↪ I) from
      hu.le.trans ((hc δ hδ).trans_eq (mk_ord_toType _).symm))
    refine ⟨Function.extend e (fun x : U => x.val.val) (fun _ => δ),fun a ha => ?_⟩
    obtain ⟨x,hx,l⟩ := hU ⟨a,ha⟩
    refine ⟨e ⟨x,hx⟩,?_⟩
    rw [e.injective.extend_apply]
    exact ⟨l,x.property⟩
  choose! c hcol using column
  obtain ⟨i,hi⟩ := cofinal_stationary_fibers
    ((hk.trans_lt hkt).trans_eq co.symm).ne' small hs
    ((mk_ord_toType κ).trans_lt (hkt.trans_eq co.symm)) (fun i δ => c δ i) hcol
  let B := {b | Stationary {δ ∈ S | c δ i = b}}
  obtain ⟨e⟩ := (show Nonempty (X ↪ B) from
    (mk_ord_toType τ).le.trans (co.symm.le.trans (Order.cof_le hi)))
  apply partition_of_disjoint (fun j : X => {δ ∈ S | c δ i = (e j).val})
    (fun j => (e j).property) (fun _ _ h => h.1)
  intro a b hab
  exact disjoint_left.mpr fun _ ha hb =>
    hab (e.injective (Subtype.ext (ha.2.symm.trans hb.2)))

end Stationary
end InfinitaryCombinatorics
