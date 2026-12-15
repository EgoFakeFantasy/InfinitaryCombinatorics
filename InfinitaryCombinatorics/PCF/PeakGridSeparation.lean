import InfinitaryCombinatorics.PCF.PeakMeshExtension

/-!
# A higher ambient pure row cannot be covered at a lower level
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- The test is on the whole original admissible set C, not just
on the stationary grid. A true label below μ has an address, and
continuity puts that address at or above the cut. -/
theorem higher_row_not_covered (hm : μ.IsSingular)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hG : JechSystem (rowArray k) G) (hij : n < m)
    (hr : ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m)))
    (hX : X ⊆ C) (hi : i ∈ StrictLimitPoints X)
    (he : ∀ j ∈ X, j < i → (j,m+1) ∈ G (finStep (k i) (n+1))) : False := by
  have h0 (j) := (hu.trans (hk j)).le
  have hs (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hi)
  have hsi := hc.singular hg hi' hu (hk i)
  obtain ⟨U,hU⟩ := prefix_cut_exists hi
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (h0 j) m) hU.ultra
  have hv : ν ≤ finStep (k i) (n+1) := pairedRow_le_of_generator h0 hs hG hU.ultra ht
    (U.eventually_mono hU.sites fun j hj => he j hj.1 hj.2)
  obtain ⟨t,heq⟩ := hr ν (hv.trans_lt (finStep_lt (hb i) hm _))
    ⟨U,hU.ultra,fun hn => (hU.ultra.small_iff_not_eventually _).mp hn
      (U.eventually_mono hU.sites fun _ hj => hX hj.1),ht⟩
  have hl := hU.lower hc hg hi' hsi (fun j => finStep_regular (h0 j) m)
    (fun _ => lt_finStep_succ _ _) ht
  have hit : i ≤ t := le_of_not_gt fun hti =>
    hl.not_ge (heq.ge.trans (finStep_lt (hg hti) hsi _).le)
  exact ((finStep_strictMono (k i)) (Nat.succ_lt_succ hij)).not_ge
    (((finStep_strictMono_base _).monotone (hg.monotone hit)).trans (heq.le.trans hv))

end InfinitaryCombinatorics.PCF
