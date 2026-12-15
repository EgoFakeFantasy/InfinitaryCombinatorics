import InfinitaryCombinatorics.PCF.PanelMapLaw

/-!
# Every allowed projection preserves the original terminal defect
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

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem FloorAtlas.preserve (h : FloorAtlas k B R T i τ F) (hs : AtlasMap k B T i F g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (ht : PrefixTop k E i τ)
    (hu : CutLaw T i U) (hv : TerminalDefect k μ U τ) :
    TerminalDefect k μ (U.pushforward g) τ := by
  have hx := hu.ultra.pushforward g
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hx
  have hle := (h.read hk hp hr ht ⟨_,hx,fun hn =>
    (hx.small_iff_not_eventually _).mp hn (hs.large hu),hν⟩).1
  exact ⟨hv.below,hv.missing,le_antisymm hle (hs.compare hk hp hB hu hv.value hν) ▸ hν⟩

theorem FloorAtlas.beyond (h : FloorAtlas k B R T i τ F)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hr : ∀ j ∈ R, (k j).IsSingular) (hj : j ∈ ⋃ n, F n) : i ≤ j := by
  obtain ⟨W,hW,hv⟩ := (h.true_value hj).2
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ R) hW.strict_limit)
  have hlt := hW.lower hc hg hi (hc.singular hg hi hu (hk i))
    (fun t => rowArray_regular (fun v => (hu.trans (hk v)).le) (t,0))
    (base_lt_horizontalRow k 0) hv
  by_contra! hn
  obtain ⟨t,ht,hjt,hti⟩ := hW.strict_limit.2 _ hn
  exact hlt.not_ge (Order.succ_le_iff.mpr ((omegaStep_le (hg hjt) (hr _ ht)).trans_lt (hg hti)))

end InfinitaryCombinatorics.PCF
