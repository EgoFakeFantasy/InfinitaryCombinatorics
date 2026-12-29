import InfinitaryCombinatorics.MAD.BlockRows
import InfinitaryCombinatorics.Bridges.TopologyByExample.MAD

/-!
# Positive width from simultaneous hits

After a finite deletion, select more fresh members than the proposed
width bound. Local finiteness leaves a row where they are all hit and
each hit avoids the deleted members and all the other selected members.
The blocks themselves need not be finite.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem positive_of_many_hits {A : Set (Set ℕ)} {W E : Set ℕ} {C L : ℕ → Set ℕ}
    (ha : ADFamily A) (hl : ∀ x, {n | x ∈ C n}.Finite) (inf : E.Infinite)
    (inj : Function.Injective L) (mem : ∀ i, L i ∈ A)
    (hit : ∀ i, {n ∈ E | ¬ (L i ∩ (W ∩ C n)).Nonempty}.Finite) :
    Positive (generatedMod (blockWidth C) A) W := by
  classical
  intro small
  obtain ⟨F,fin,sub,r,bound⟩ := (generatedMod_small (blockWidth C) A W).mp small
  obtain ⟨G,fresh,fg,num⟩ :=
    ((infinite_range_of_injective inj).sdiff fin).exists_subset_ncard_eq (r + 1)
  have ga : G ⊆ A := fun _ h => range_subset_iff.mpr mem (fresh h).1
  let others (a : Set ℕ) := F ∪ (G \ {a})
  let bad (a : Set ℕ) := {n ∈ E | ¬ (a ∩ (W ∩ C n)).Nonempty} ∪
    ⋃ x ∈ a ∩ ⋃₀ others a, {n | x ∈ C n}
  have few (a) (ma : a ∈ G) : (bad a).Finite := by
    have out : a ∉ others a := fun m =>
      Or.elim m (fresh ma).2 (fun h => h.2 rfl)
    have overlap : (a ∩ ⋃₀ others a).Finite :=
      TBE.MADSlicing.finite_inter_sUnion (F := others a) (TBE.ad_iff.mpr ha)
        (fin.union (fg.subset sdiff_subset)) (union_subset sub (sdiff_subset.trans ga))
        (ga ma) out
    obtain ⟨i,rfl⟩ := (fresh ma).1
    exact (hit i).union (overlap.biUnion fun x _ => hl x)
  obtain ⟨n,hn,good⟩ := inf.exists_notMem_finite (fg.biUnion few)
  have pick (a) (ma : a ∈ G) : ∃ x ∈ a, x ∈ W ∩ C n ∧ x ∉ ⋃₀ others a := by
    have ok : n ∉ bad a := fun m => good (mem_iUnion₂.mpr ⟨a,ma,m⟩)
    have meets : (a ∩ (W ∩ C n)).Nonempty :=
      Classical.byContradiction fun h => ok (Or.inl ⟨hn,h⟩)
    obtain ⟨x,hx,t⟩ := meets
    exact ⟨x,hx,t,fun m => ok (Or.inr (mem_iUnion₂.mpr ⟨x,⟨hx,m⟩,t.2⟩))⟩
  choose! x hx row off using pick
  have maps : MapsTo x G ((W \ ⋃₀ F) ∩ C n) := by
    intro a ma
    refine ⟨⟨(row a ma).1,?_⟩,(row a ma).2⟩
    rintro ⟨b,mb,t⟩
    exact off a ma ⟨b,Or.inl mb,t⟩
  have distinct : InjOn x G := by
    intro a ma b mb eq
    by_contra ne
    exact off a ma ⟨b,Or.inr ⟨mb,fun h => ne (Eq.symm h)⟩,eq.symm ▸ hx b mb⟩
  have le : G.encard ≤ (r : ENat) := (encard_le_encard_of_injOn maps distinct).trans (bound n)
  rw [← fg.cast_ncard_eq,num,ENat.natCast_le_natCast] at le
  exact Nat.not_succ_le_self r le

end InfinitaryCombinatorics.MADTheory.BlockRows
