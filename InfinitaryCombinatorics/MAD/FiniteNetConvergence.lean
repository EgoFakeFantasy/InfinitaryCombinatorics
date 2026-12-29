import InfinitaryCombinatorics.MAD.WidthConvergence
import Mathlib.Order.SuccPred.ENat
import Mathlib.Data.Nat.Nth

/-!
# Positive convergence from bounded finite selections

The permitted packet sizes may grow with the level. A selection on
infinitely many levels yields an ordinary convergent restriction by
taking the union of the selected packets. A packet of size m+1 in
one block defeats the width bound m.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Topology

/-- The indexed form of bounded finite selection. Every level is a
π-network at the same point, tested on the images of its packets. -/
def BoundedFiniteNetSelection (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (u : ℕ → X) (x : X) (P : ℕ → Set (Finset ℕ)),
    (∀ m, ∃ k : ℕ, ∀ s ∈ P m, s.Nonempty ∧ s.card ≤ k) →
    (∀ m, ∀ V ∈ 𝓝 x, ∃ s ∈ P m, (s : Set ℕ) ⊆ u ⁻¹' V) →
    ∃ S : Set ℕ, S.Infinite ∧ ∃ p : ℕ → Finset ℕ, (∀ m ∈ S, p m ∈ P m) ∧
      ∀ V ∈ 𝓝 x, ∃ N, ∀ m ∈ S, N ≤ m → (p m : Set ℕ) ⊆ u ⁻¹' V

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
  {C : ℕ → Set ℕ} {Y : Set ℕ}

theorem packet_union_converges {S : Set ℕ} {p : ℕ → Finset ℕ}
    (conv : ∀ V ∈ 𝓝 x, ∃ N, ∀ m ∈ S, N ≤ m → (p m : Set ℕ) ⊆ u ⁻¹' V)
    (V : Set X) (hv : V ∈ 𝓝 x) :
    AlmostSubset (⋃ m ∈ S, (p m : Set ℕ)) (u ⁻¹' V) := by
  obtain ⟨N,tail⟩ := conv V hv
  apply ((finite_Iio N).biUnion fun m _ => (p m).finite_toSet).subset
  rintro n ⟨hn,out⟩
  obtain ⟨m,hm,mem⟩ := mem_iUnion₂.mp hn
  have early : m < N := lt_of_not_ge fun le => out (tail m hm le mem)
  exact mem_iUnion₂.mpr ⟨m,early,mem⟩

/-- Unrestricted packets recover the ordinary finite-set ideal. -/
theorem blockWidth_univ : blockWidth (fun _ => univ) = PcfProject.Ideal.finiteSet ℕ := by
  apply PcfProject.Ideal.ext
  intro p
  constructor
  · rintro ⟨r,bound⟩
    have le : ({i | p i} ∩ univ : Set ℕ).encard ≤ r := bound 0
    rw [inter_univ] at le
    exact finite_of_encard_le_coe le
  intro fin
  have hf : {i | p i}.Finite := fin
  refine ⟨{i | p i}.ncard,fun _ => ?_⟩
  exact (encard_le_encard inter_subset_left).trans_eq hf.cast_ncard_eq.symm

theorem exists_width_packet (hy : Positive (blockWidth C) Y) (m : ℕ) :
    ∃ s : Finset ℕ, s.card = m+1 ∧ (s : Set ℕ) ⊆ Y ∧ ∃ k, (s : Set ℕ) ⊆ C k := by
  have room : ∃ k, (m : ENat) < (Y ∩ C k).encard := by
    by_contra! narrow
    exact hy ⟨m,narrow⟩
  obtain ⟨k,lt⟩ := room
  rw [← ENat.natCast_add_one_le_iff,← Nat.cast_succ] at lt
  obtain ⟨B,sub,card⟩ := exists_subset_encard_eq lt
  have fin := finite_of_encard_eq_coe card
  refine ⟨fin.toFinset,?_,?_,k,?_⟩
  · exact ENat.natCast_inj.mp (fin.encard_eq_coe_toFinset_card.symm.trans card)
  · rw [fin.coe_toFinset]
    exact sub.trans inter_subset_left
  · rw [fin.coe_toFinset]
    exact sub.trans inter_subset_right

theorem positive_width_of_packets
    (pack : ∀ r : ℕ, ∃ s : Finset ℕ, r < s.card ∧ (s : Set ℕ) ⊆ Y ∧
      ∃ k, (s : Set ℕ) ⊆ C k) : Positive (blockWidth C) Y := by
  rintro ⟨r,bound⟩
  obtain ⟨s,lt,inside,k,block⟩ := pack r
  have le := (encard_le_encard (subset_inter inside block)).trans (bound k)
  rw [encard_coe_eq_coe_finsetCard,Nat.cast_le] at le
  exact lt.not_ge le

namespace BoundedFiniteNetSelection

/-- Keep a prescribed positive cluster point. Neither finiteness nor
local finiteness of the blocks is required. -/
theorem width_converges (h : BoundedFiniteNetSelection X)
    (cluster : ∀ V ∈ 𝓝 x, Positive (blockWidth C) (Y ∩ u ⁻¹' V)) :
    ∃ Z ⊆ Y, Positive (blockWidth C) Z ∧ ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  let P (m : ℕ) := {s : Finset ℕ | s.card = m+1 ∧ (s : Set ℕ) ⊆ Y ∧
    ∃ k, (s : Set ℕ) ⊆ C k}
  have bounded (m) : ∃ k : ℕ, ∀ s ∈ P m, s.Nonempty ∧ s.card ≤ k := by
    refine ⟨m+1,fun s hs => ⟨Finset.card_pos.mp ?_,hs.1.le⟩⟩
    rw [hs.1]
    exact Nat.succ_pos _
  have net : ∀ m, ∀ V ∈ 𝓝 x, ∃ s ∈ P m, (s : Set ℕ) ⊆ u ⁻¹' V := by
    intro m V hv
    obtain ⟨s,card,sub,block⟩ := exists_width_packet (cluster V hv) m
    exact ⟨s,⟨card,sub.trans inter_subset_left,block⟩,sub.trans inter_subset_right⟩
  obtain ⟨S,inf,p,mem,conv⟩ := h u x P bounded net
  refine ⟨⋃ m ∈ S, (p m : Set ℕ),?_,?_,packet_union_converges conv⟩
  · intro i hi
    obtain ⟨m,hm,hit⟩ := mem_iUnion₂.mp hi
    exact (mem m hm).2.1 hit
  apply positive_width_of_packets
  intro r
  obtain ⟨m,hm,late⟩ := inf.exists_gt r
  refine ⟨p m,?_,fun _ h => mem_iUnion₂.mpr ⟨m,hm,h⟩,(mem m hm).2.2⟩
  rw [(mem m hm).1]
  exact late.trans (Nat.lt_succ_self _)

theorem fin_converges (h : BoundedFiniteNetSelection X)
    (cluster : ∀ V ∈ 𝓝 x, (Y ∩ u ⁻¹' V).Infinite) :
    ∃ Z ⊆ Y, Z.Infinite ∧ ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  have pos : ∀ V ∈ 𝓝 x, Positive (blockWidth (fun _ => univ)) (Y ∩ u ⁻¹' V) := by
    rw [blockWidth_univ]
    exact cluster
  obtain ⟨Z,sub,large,conv⟩ := h.width_converges pos
  rw [blockWidth_univ] at large
  exact ⟨Z,sub,large,conv⟩

variable [CountablyCompactSpace X]

theorem subsequence_on (h : BoundedFiniteNetSelection X) (u : ℕ → X)
    (T : Set ℕ) (inf : T.Infinite) :
    ∃ R ⊆ T, R.Infinite ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset R (u ⁻¹' V) := by
  obtain ⟨x,hx⟩ := infinite_visits_on u inf
  obtain ⟨R,sub,large,conv⟩ := h.fin_converges hx
  exact ⟨R,sub,large,x,conv⟩

theorem subsequence (h : BoundedFiniteNetSelection X) (u : ℕ → X) :
    ∃ (x : X) (e : ℕ → ℕ), StrictMono e ∧ Tendsto (u ∘ e) atTop (𝓝 x) := by
  obtain ⟨R,_,inf,x,conv⟩ := h.subsequence_on u univ infinite_univ
  let e := Nat.nth (· ∈ R)
  have mono : StrictMono e := Nat.nth_strictMono (p := (· ∈ R)) inf
  have eq : range e = R := Nat.range_nth_of_infinite (p := (· ∈ R)) inf
  refine ⟨x,e,mono,tendsto_def.mpr ?_⟩
  intro V hv
  obtain ⟨b,hb⟩ := (conv V hv).bddAbove
  apply (mono.tendsto_atTop.eventually (eventually_gt_atTop b)).mono
  intro i hi
  exact of_not_not fun miss => hi.not_ge (hb ⟨eq ▸ mem_range_self i,miss⟩)

theorem seqCompactSpace (h : BoundedFiniteNetSelection X) : SeqCompactSpace X := by
  constructor
  intro v _
  obtain ⟨y,e,mono,lim⟩ := h.subsequence v
  exact ⟨y,mem_univ _,e,mono,lim⟩

theorem blockWidth_cluster (h : BoundedFiniteNetSelection X)
    (pos : Positive (blockWidth C) Y) (u : ℕ → X) :
    ∃ x, ∀ V ∈ 𝓝 x, Positive (blockWidth C) (Y ∩ u ⁻¹' V) :=
  blockWidth_cluster_of_subsequence h.subsequence_on pos u

end BoundedFiniteNetSelection
end InfinitaryCombinatorics.MADTheory
