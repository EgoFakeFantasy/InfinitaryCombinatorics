import InfinitaryCombinatorics.PCF.TailRowLevel

/-!
# A finite upper bound on all realized heights, including at countable cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
theorem SelfRowCap.exists_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hl : i ∈ StrictLimitPoints S) (hn : d < n) :
    ∃ m ≥ n, TailRowLevel k S i n m := by
  obtain ⟨U,hu⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hu.ultra
  obtain ⟨m,hm,rfl⟩ := h.law_height hk hp hg hc hi hn hu ht
  exact ⟨m,hm,U,hu,ht⟩

/-- The maximum below is taken on the *whole* prefix. We only need
a bound on the heights; no tail witness for this maximum is asserted. -/
theorem SelfRowCap.height_ceiling (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hl : i ∈ StrictLimitPoints S) (hn : d < n) :
    ∃ r : ℕ, ∀ m, TailRowLevel k S i n m → m ≤ r := by
  obtain ⟨j,hj⟩ := hl.1
  obtain ⟨t,ht,_,hti⟩ := hl.2 j hj
  obtain ⟨τ,hτ,hmax,_⟩ := support_maximum (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) (fun j => (hp j).trans (lt_finStep_succ _ n))
    (show (S ∩ Iio i).Nonempty from ⟨t,ht,hti⟩)
  have bound (m) (hm : TailRowLevel k S i n m) : finStep (k i) (m+1) ≤ τ := by
    obtain ⟨U,hu,ht⟩ := hm
    exact hmax _ ⟨U,hu.ultra,fun hs => (hu.ultra.small_iff_not_eventually _).mp hs
      hu.sites,ht⟩
  obtain ⟨m,_,hm⟩ := h.exists_height hk hp hg hc hi hl hn
  obtain ⟨r,_,he⟩ := h.finite_height hk hp hi hn hτ ((lt_finStep_succ _ m).trans_le (bound m hm))
  exact ⟨r,fun s hs => Nat.le_of_succ_le_succ
    ((finStep_strictMono _).le_iff_le.mp ((bound s hs).trans_eq he))⟩

end InfinitaryCombinatorics.PCF
