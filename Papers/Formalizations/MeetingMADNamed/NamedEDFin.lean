import Formalizations.MeetingMADNamed.NamedClique
import Mathlib.Data.Set.Card

/-!
# ED_fin is exactly the arity-one block clique ideal

The ED_fin carrier has row n of size n+1, as in its usual definition.
The coordinatewise singleton map shifts the row index by one and gives
a literal equivalence of ideals, not merely a comparison of abstract norms.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

noncomputable section

def edFinDomain (n : ℕ) : Set ℕ := ↑(Finset.range (n+1))
abbrev EDFinPoint := Tagged edFinDomain

def edFinIdeal : SetIdeal EDFinPoint where
  Small S := ∃ K : ℕ, ∀ n, (trace edFinDomain {x | S x} n).ncard ≤ K
  empty_small := by
    change ∃ K : ℕ, ∀ n, (trace edFinDomain ∅ n).ncard ≤ K
    rw [trace_empty]
    exact ⟨0,by simp⟩
  subset_small h hs := by
    obtain ⟨K,hK⟩ := h
    exact ⟨K,fun n =>
      (Set.ncard_le_ncard (trace_mono (fun _ hx => hs _ hx) n)
        ((Finset.range (n+1)).finite_toSet.subset (trace_admissible _ _ n))).trans (hK n)⟩
  union_small := by
    intro S T hS hT
    obtain ⟨K,hK⟩ := hS
    obtain ⟨L,hL⟩ := hT
    refine ⟨K+L,?_⟩
    intro n
    change (trace edFinDomain ({x | S x} ∪ {x | T x}) n).ncard ≤ K+L
    rw [trace_union]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hK n) (hL n))

theorem edFin_row_bound (S : Set EDFinPoint) (n : ℕ) :
    (trace edFinDomain S n).ncard ≤ n+1 := by
  have h := Set.ncard_le_ncard (trace_admissible _ S n) (Finset.range (n+1)).finite_toSet
  change (trace edFinDomain S n).ncard ≤ (↑(Finset.range (n+1)) : Set ℕ).ncard at h
  rw [Set.ncard_coe_finset,Finset.card_range] at h
  exact h

theorem edFin_small_iff_tail (S : Set EDFinPoint) :
    edFinIdeal.Small (· ∈ S) ↔
      ∃ K N : ℕ, ∀ n ≥ N, (trace edFinDomain S n).ncard ≤ K := by
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨K,0,fun n _ => hK n⟩
  · rintro ⟨K,N,hN⟩
    refine ⟨max K N,fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · change (trace edFinDomain S n).ncard ≤ max K N
      have h := edFin_row_bound S n
      omega

noncomputable def oneRankPool (V : Finset ℕ) (H : Set (Finset ℕ)) : Finset ℕ := by
  classical
  exact V.filter (fun i => ({i} : Finset ℕ) ∈ H)

theorem cliqueRank_one_eq (V : Finset ℕ) (H : Set (Finset ℕ)) :
    cliqueRank 1 V H = (oneRankPool V H).card := by
  classical
  unfold oneRankPool
  let U := V.filter (fun i => ({i} : Finset ℕ) ∈ H)
  have hUV := Finset.filter_subset (fun i => ({i} : Finset ℕ) ∈ H) V
  apply le_antisymm
  · apply cliqueRank_le_iff.mpr
    intro X hXV hX
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨hXV hx,
      hX {x} (Finset.singleton_subset_iff.mpr hx) (by simp)⟩
  · apply card_le_cliqueRank hUV
    intro e he hc
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
    exact (Finset.mem_filter.mp (he (by simp))).2

def edToKr (p : EDFinPoint) : KrPoint 1 :=
  ⟨(p.val.1+1,{p.val.2}),⟨Finset.singleton_subset_iff.mpr p.property,by simp⟩⟩

def krOneVertex (p : KrPoint 1) : ℕ :=
  Classical.choose (Finset.card_eq_one.mp p.property.2)

theorem krOneVertex_spec (p : KrPoint 1) : p.val.2 = {krOneVertex p} :=
  Classical.choose_spec (Finset.card_eq_one.mp p.property.2)

def krToEd (p : KrPoint 1) : EDFinPoint := by
  let x := krOneVertex p
  have hx : x ∈ Finset.range p.val.1 := by
    apply p.property.1
    rw [krOneVertex_spec]
    simp [x]
  have hx' := Finset.mem_range.mp hx
  exact ⟨(p.val.1-1,x),Finset.mem_range.mpr (by omega)⟩

theorem krToEd_edToKr (p : EDFinPoint) : krToEd (edToKr p) = p := by
  apply Subtype.ext
  have h := krOneVertex_spec (edToKr p)
  change ({p.val.2} : Finset ℕ) = {krOneVertex (edToKr p)} at h
  have he : p.val.2 = krOneVertex (edToKr p) := Finset.singleton_inj.mp h
  exact Prod.ext (by simp [krToEd,edToKr]) he.symm

theorem edToKr_krToEd (p : KrPoint 1) : edToKr (krToEd p) = p := by
  apply Subtype.ext
  have hx : krOneVertex p ∈ Finset.range p.val.1 := by
    apply p.property.1
    rw [krOneVertex_spec]
    simp
  have hn := Finset.mem_range.mp hx
  apply Prod.ext
  · change p.val.1-1+1 = p.val.1
    omega
  · exact (krOneVertex_spec p).symm

noncomputable def edFinEquivKrOne : EDFinPoint ≃ KrPoint 1 :=
  ⟨edToKr,krToEd,krToEd_edToKr,edToKr_krToEd⟩

/-- Exact row rank under the singleton edge map. -/
theorem edFin_row_rank (S : Set (KrPoint 1)) (n : ℕ) :
    krRank 1 (n+1) (trace _ S (n+1)) =
      (trace edFinDomain (edToKr ⁻¹' S) n).ncard := by
  classical
  unfold krRank
  rw [cliqueRank_one_eq]
  unfold oneRankPool
  have he : (↑((Finset.range (n+1)).filter
      (fun i => ({i} : Finset ℕ) ∈ trace (krDomain 1) S (n+1))) : Set ℕ) =
      trace edFinDomain (edToKr ⁻¹' S) n := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,⟨hlegal,hS⟩⟩ := Finset.mem_filter.mp h
      exact ⟨hx,hS⟩
    · rintro ⟨hx,hS⟩
      exact Finset.mem_filter.mpr ⟨hx,⟨(edToKr ⟨(n,x),hx⟩).property,hS⟩⟩
  rw [← he,Set.ncard_coe_finset]

/-- Smallness is preserved and reflected exactly. -/
theorem krOne_small_iff_edFin_preimage (S : Set (KrPoint 1)) :
    (krIdeal 1).Small (· ∈ S) ↔ edFinIdeal.Small (· ∈ edToKr ⁻¹' S) := by
  rw [edFin_small_iff_tail]
  constructor
  · intro h
    obtain ⟨K,N,hN⟩ := h
    refine ⟨K,N,fun n hn => ?_⟩
    rw [← edFin_row_rank]
    exact hN (n+1) (by omega)
  · rintro ⟨K,N,hN⟩
    refine ⟨K,N+1,fun n hn => ?_⟩
    have hn' : n-1+1 = n := by omega
    have h := hN (n-1) (by omega)
    rw [← edFin_row_rank,hn'] at h
    exact h

theorem krOne_katetov_edFin : SetIdeal.Katetov (krIdeal 1) edFinIdeal :=
  ⟨edToKr,fun S hS => (krOne_small_iff_edFin_preimage S).1 hS⟩

theorem edFin_katetov_krOne : SetIdeal.Katetov edFinIdeal (krIdeal 1) := by
  refine ⟨krToEd,?_⟩
  intro S hS
  apply (krOne_small_iff_edFin_preimage (krToEd ⁻¹' S)).2
  have he : edToKr ⁻¹' (krToEd ⁻¹' S) = S := by
    ext p
    simp [krToEd_edToKr]
  rwa [he]

theorem edFin_katetov_square : SetIdeal.Katetov edFinIdeal squareIdeal :=
  edFin_katetov_krOne.trans (krIdeal_katetov_square 1 (by decide))

end

end Formalizations.MeetingMAD


