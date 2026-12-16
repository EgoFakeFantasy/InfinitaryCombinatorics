import InfinitaryCombinatorics.PCF.CutContactSupply

/-!
# Even a changing finite family of genuine low-rank support sets cannot swallow a window
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
/-- Each listed subset of the original array has all its possible values
bounded by the cut terminal. The lists can change from row to row. -/
def LowArrayCap (k : Point δ → Cardinal.{u}) (i : Point δ)
    (B : Set (Point δ × ℕ)) : Prop :=
  ∀ τ, OnSupport (rowArray k) B τ → τ ≤ horizontalRow k 0 i

theorem JechSystem.cap (g : JechSystem (rowArray k) G) (h : τ ≤ horizontalRow k 0 i) :
    LowArrayCap k i (G τ) := by
  rintro ν ⟨U,hu,hs,ht⟩
  exact (g.tcf_le_of_mem hu ht ((hu.small_or_compl_small _).resolve_left hs)).trans h

theorem LowArrayCap.reject {B : Set (Point δ × ℕ)} (z : LowArrayCap k i B)
    (h : CutRowData k μ G C) (w : CutLaw E i U) (v : FullRowsOn k U i a τ)
    (ha : a ≤ n) (hn : 0 < n) :
    U.Eventually fun j => (j,n+1) ∉ B := by
  obtain ⟨ν,_,ht,hl⟩ := v.2.2 n ha
  let D := U.pushforward (fun j => (j,n+1))
  have hv := w.ultra.pushforward (fun j => (j,n+1))
  have ht' := (readout_tcf_iff (fun j => (j,n+1)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1)) w.ultra _).mpr ht
  have hh : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ hn)
  have hs : D.Small B := by
    by_contra hh'
    exact (hh.trans_le hl).not_ge (z ν ⟨D,hv,hh',ht'⟩)
  exact D.subset_small hs (fun _ hx => not_not.mp hx)

theorem LowArrayCap.combine {F : Finset (Set (Point δ × ℕ))}
    (h : ∀ B ∈ F, LowArrayCap k i B) : LowArrayCap k i {x | ∃ B ∈ F, x ∈ B} := by
  rintro ν ⟨U,hu,hs,ht⟩
  obtain ⟨B,hB,h'⟩ := hu.exists_eventually_of_finset_cover (P := fun B x => x ∈ B)
    F ((hu.small_or_compl_small _).resolve_left hs)
  exact h B hB ν ⟨U,hu,fun hx => (hu.small_iff_not_eventually _).mp hx h',ht⟩

end InfinitaryCombinatorics.PCF
