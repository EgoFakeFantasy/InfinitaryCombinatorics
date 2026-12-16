import InfinitaryCombinatorics.PCF.OriginalAddressTable

/-!
# One club for the whole countable table, fixed before the outer cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
def ClosedAddresses (s : ℕ → Point δ → Point δ) (i : Point δ) : Prop :=
  ∀ n j, j < i → s n j < i

theorem closedAddresses_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (s : ℕ → Point δ → Point δ) : ∃ D, IsClub D ∧ ∀ i ∈ D, ClosedAddresses s i := by
  choose D hD hs using fun n => club_closed_below hd hu (s n)
  exact ⟨⋂ n, D n,cut_countable_club hd hu hD,
    fun i hi n => hs n i (Set.mem_iInter.mp hi n)⟩

theorem LateCutKernel.address_gap (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (t : ActualAddressTable k μ T W s)
    (hj : j ∈ T) (hn : a ≤ n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) (W j)) (length ν))
    (hb : ν < μ) :
    j < s n j ∧ omegaStep (k j) ≤ k (s n j) := by
  obtain ⟨_,_,_,_,_,hh⟩ := v.actual j hj
  obtain ⟨γ,_,hv,hg⟩ := hh n hn
  have he : γ = ν := unique_tcf _ hv ht
  have hs : omegaStep (k j) ≤ k (s n j) :=
    (finStep_strictMono_base (n+1)).le_iff_le.mp
      (hg.trans_eq (he.trans (t n j hj ν hb ht).symm))
  exact ⟨h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hs),hs⟩

end InfinitaryCombinatorics.PCF
