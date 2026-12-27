import Formalizations.MeetingMADNamed.NamedClique
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card

/-! 
# Global bounded-clique and finite-chromatic ideals

These are on the actual domain of finite edges of prescribed cardinality.
The comparison uses a literal forgotten-tag map from the block source.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

noncomputable section

abbrev GlobalEdge (r : ℕ) := {e : Finset ℕ // e.card = r}

def graphEdges {r : ℕ} (S : Set (GlobalEdge r)) : Set (Finset ℕ) :=
  Subtype.val '' S

def globalCliqueSmall (r : ℕ) (S : Set (GlobalEdge r)) : Prop :=
  ∃ K : ℕ, ∀ V : Finset ℕ, Clique r (graphEdges S) V → V.card ≤ K

theorem globalCliqueSmall_mono {r : ℕ} {S T : Set (GlobalEdge r)}
    (h : S ⊆ T) (hT : globalCliqueSmall r T) : globalCliqueSmall r S := by
  obtain ⟨K,hK⟩ := hT
  exact ⟨K,fun V hV => hK V (hV.mono (Set.image_mono h))⟩

def globalCliqueIdeal (r : ℕ) : SetIdeal (GlobalEdge r) where
  Small S := globalCliqueSmall r {x | S x}
  empty_small := by
    refine ⟨r,?_⟩
    intro V hV
    have h : Clique r ∅ V := by simpa [graphEdges] using hV
    exact (card_le_cliqueRank (Finset.Subset.refl _) h).trans (clique_empty_bound r V)
  subset_small h hsub := globalCliqueSmall_mono (fun _ hx => hsub _ hx) h
  union_small := by
    intro S T hS hT
    obtain ⟨K,hK⟩ := hS
    obtain ⟨L,hL⟩ := hT
    obtain ⟨M,hM⟩ := clique_union_bound r K L
    refine ⟨M,?_⟩
    intro V hV
    have hA : cliqueRank r V (graphEdges {x : GlobalEdge r | S x}) ≤ K :=
      cliqueRank_le_iff.mpr (fun U _ hU => hK U hU)
    have hB : cliqueRank r V (graphEdges {x : GlobalEdge r | T x}) ≤ L :=
      cliqueRank_le_iff.mpr (fun U _ hU => hL U hU)
    have hC : Clique r (graphEdges {x : GlobalEdge r | S x} ∪
        graphEdges {x : GlobalEdge r | T x}) V := by
      change Clique r (graphEdges ({x : GlobalEdge r | S x} ∪ {x | T x})) V at hV
      unfold graphEdges at hV ⊢
      rwa [Set.image_union] at hV
    exact (card_le_cliqueRank (Finset.Subset.refl _) hC).trans (hM _ _ _ hA hB)

theorem globalCliqueIdeal_proper (r : ℕ) : (globalCliqueIdeal r).IsProper := by
  intro h
  obtain ⟨K,hK⟩ := h
  have hcl : Clique r (graphEdges (Set.univ : Set (GlobalEdge r))) (Finset.range (K+1)) := by
    intro e he hc
    exact ⟨⟨e,hc⟩,Set.mem_univ _,rfl⟩
  have hc := hK _ hcl
  simp at hc

def forgetEdgeTag (r : ℕ) (p : KrPoint r) : GlobalEdge r :=
  ⟨p.val.2,p.property.2⟩

theorem globalCliqueIdeal_katetov_kr (r : ℕ) :
    SetIdeal.Katetov (globalCliqueIdeal r) (krIdeal r) := by
  refine ⟨forgetEdgeTag r,?_⟩
  intro S hs
  obtain ⟨K,hK⟩ := hs
  change Small (krRank r) (trace _ (forgetEdgeTag r ⁻¹' S))
  refine ⟨K,0,?_⟩
  intro n hn
  apply cliqueRank_le_iff.mpr
  intro V hV hcl
  apply hK V
  exact hcl.mono (fun e h => by
    obtain ⟨he,hS⟩ := h
    exact ⟨⟨e,he.2⟩,hS,rfl⟩)

abbrev graphBCIdeal : SetIdeal (GlobalEdge 2) := globalCliqueIdeal 2

/-- Finite chromatic number is expressed by a coloring into natural
numbers with finite range, injective on each actual two-element edge. -/
def finiteChromatic (S : Set (GlobalEdge 2)) : Prop :=
  ∃ c : ℕ → ℕ, (Set.range c).Finite ∧ ∀ e ∈ S, Set.InjOn c (↑e.val : Set ℕ)

def graphFCIdeal : SetIdeal (GlobalEdge 2) where
  Small S := finiteChromatic {x | S x}
  empty_small := ⟨fun _ => 0,by simp,fun _ h => False.elim h⟩
  subset_small h hsub := by
    obtain ⟨c,hc,hcol⟩ := h
    exact ⟨c,hc,fun e he => hcol e (hsub _ he)⟩
  union_small := by
    intro S T hS hT
    obtain ⟨c,hc,hcol⟩ := hS
    obtain ⟨d,hd,hdcol⟩ := hT
    let f := fun x => Nat.pair (c x) (d x)
    have hf : (Set.range f).Finite := by
      apply ((hc.prod hd).image (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).subset
      rintro _ ⟨x,rfl⟩
      exact ⟨(c x,d x),⟨Set.mem_range_self _,Set.mem_range_self _⟩,rfl⟩
    refine ⟨f,hf,?_⟩
    intro e he
    intro x hx y hy hxy
    have hpair : (c x,d x) = (c y,d y) := Nat.pairEquiv.injective hxy
    rcases he with he | he
    · exact hcol e he hx hy (congrArg Prod.fst hpair)
    · exact hdcol e he hx hy (congrArg Prod.snd hpair)

theorem graphFC_small_implies_BC {S : Set (GlobalEdge 2)}
    (h : graphFCIdeal.Small (· ∈ S)) : graphBCIdeal.Small (· ∈ S) := by
  obtain ⟨c,hc,hcol⟩ := h
  refine ⟨(Set.range c).ncard,?_⟩
  intro V hV
  have hinj : Set.InjOn c (↑V : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hn
    let e : Finset ℕ := {x,y}
    have he : e.card = 2 := by simp [e,hn]
    have heV : e ⊆ V := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    obtain ⟨w,hw,hwe⟩ := hV e heV he
    have hwx : x ∈ w.val := by rw [hwe]; simp [e]
    have hwy : y ∈ w.val := by rw [hwe]; simp [e]
    exact hn (hcol w hw hwx hwy hxy)
  have hcard : (↑V : Set ℕ).ncard ≤ (Set.range c).ncard :=
    Set.ncard_le_ncard_of_injOn c (fun x _ => Set.mem_range_self x) hinj hc
  simpa using hcard

theorem graphFC_katetov_BC : SetIdeal.Katetov graphFCIdeal graphBCIdeal :=
  ⟨id,fun S hS => graphFC_small_implies_BC hS⟩

theorem graphBC_katetov_square : SetIdeal.Katetov graphBCIdeal squareIdeal :=
  (globalCliqueIdeal_katetov_kr 2).trans (krIdeal_katetov_square 2 (by decide))

theorem graphFC_katetov_square : SetIdeal.Katetov graphFCIdeal squareIdeal :=
  graphFC_katetov_BC.trans graphBC_katetov_square

theorem graphFC_proper : graphFCIdeal.IsProper :=
  by
    intro h
    change graphFCIdeal.Small (· ∈ (Set.univ : Set (GlobalEdge 2))) at h
    have hB := graphFC_small_implies_BC h
    exact globalCliqueIdeal_proper 2 hB

end

end Formalizations.MeetingMAD


