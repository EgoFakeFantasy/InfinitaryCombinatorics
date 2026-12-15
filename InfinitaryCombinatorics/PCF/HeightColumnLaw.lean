import InfinitaryCombinatorics.PCF.FreeHeightArray

/-!
# Vertical minimal pp gives the original terminal value for every free height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem FreeHeights.at_site (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (j : Point δ) :
    HasTrueCofinality (frame (rowArray k) (siteColumn L j)) (length (horizontalRow k 0 j)) := by
  have hr := rowArray_regular hk
  have hs := rowArray_progressive hk hp
  have hJ : (siteColumn L j).IsUltrafilterDual := h.ultra.pushforward _
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed hr hJ
  have he := (hJ.small_or_compl_small _).resolve_left
    (ultra_generator hr hs (hB.generates ν) hJ hv)
  have hl : horizontalRow k 0 j ≤ ν := Order.lt_succ_iff.mp
    ((below_iff_onSupport hr).mp (hB.generates ν).small _
      (subset_pcfClosure hr _ (h.terminal hk hw hB he)))
  obtain ⟨a,ha⟩ := omegaStep_tail (hk j) hr hs (hw j) (r := fun n => (j,n+1))
    (fun _ => rfl) (hB.generates _)
  have hv' : (siteColumn L j).Eventually (B (horizontalRow k 0 j)) :=
    L.eventually_mono (h.tail a) fun n hn => ha _ hn
  exact (le_antisymm (hB.tcf_le_of_mem hJ hv hv') hl) ▸ hv

theorem FreeHeights.sites (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length ν)) :
    HasTrueCofinality (frame (rowArray k) (sitesOutside U L)) (length ν) := by
  have hs (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨t,_|n⟩
    · exact (hp t).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp t).trans (lt_finStep_succ _ _)
  exact fubini_tcf (rowArray_regular hk) hs (siteColumn L)
    (fun _ => h.ultra.pushforward _) (h.at_site hk hp hw hB) hU ht

end InfinitaryCombinatorics.PCF
