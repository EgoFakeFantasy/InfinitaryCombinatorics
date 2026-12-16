import InfinitaryCombinatorics.PCF.TopReturnAlternatives
import InfinitaryCombinatorics.PCF.CutRowFiniteTest

/-!
# All the local hats are a single finite test on the original array
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def cutHats (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) : Set (Point δ × ℕ) :=
  {x | ∃ r, x ∈ G (horizontalRow k r i)}

theorem CutRowData.hats_finite (h : CutRowData k μ G C) (i : Point δ) :
    ∃ R : Finset ℕ, ∀ x, x ∈ cutHats k G i ↔ ∃ n ∈ R, x ∈ G (horizontalRow k n i) := by
  obtain ⟨d,hd⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (h.system.generates _)
  refine ⟨Finset.range (d+1),fun x => ⟨?_,fun ⟨n,_,hx⟩ => ⟨n,hx⟩⟩⟩
  rintro ⟨_|n,hx⟩
  · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),hx⟩
  rcases lt_or_ge n d with hn|hn
  · exact ⟨n+1,Finset.mem_range.mpr (Nat.succ_lt_succ hn),hx⟩
  exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),h.system.transitive _ _ (hd _ hn) hx⟩

theorem CutRowData.hats_ceiling (h : CutRowData k μ G C) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length τ))
    (ha : U.Eventually fun j => (j,n) ∈ cutHats k G i) :
    τ ≤ horizontalRow k 0 i := by
  obtain ⟨F,hF,hs⟩ := h.cut_test i
  have hm : U.Eventually (fun j => ∃ γ ∈ F, (j,n) ∈ G γ) := by
    refine U.eventually_mono ha ?_
    rintro j ⟨m,hj⟩
    obtain ⟨γ,hγ,h'⟩ := hs m
    exact ⟨γ,hγ,h' hj⟩
  obtain ⟨γ,hγ,hh⟩ := hu.exists_eventually_of_finset_cover
    (P := fun β j => (j,n) ∈ G β) F hm
  have ht' := (readout_tcf_iff (fun j => (j,n)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1)) hu _).mpr ht
  exact (h.system.tcf_le_of_mem (hu.pushforward _) ht' hh).trans (hF _ hγ)

end InfinitaryCombinatorics.PCF
