import InfinitaryCombinatorics.PCF.ScreenWindow

/-!
# A maximal support and a common last height

Choose the support and heights once, before ranging over every tail
law at the same cut. The support classifies all laws that read the
specified terminal value. No minimality of the failure is needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

/-- A pointwise local witness determines the same last height at a
site, regardless of the original law that may have supplied it. -/
theorem edge_sites_select :
    ∃ f : Point δ → ℕ, ∀ j, (∃ g, EdgeSites B χ τ g j) → EdgeSites B χ τ f j := by
  classical
  let f (j : Point δ) := if h : ∃ g, EdgeSites B χ τ g j then h.choose j else 0
  refine ⟨f,?_⟩
  intro j hj
  have he : f j = hj.choose j := dif_pos hj
  unfold EdgeSites
  rw [he]
  exact hj.choose_spec

/-- A single support classifies the given value among all legal tail
laws over C at i, and the slab is for the bounded ideal on that support. -/
def MaximalEdgeAt (k : Point δ → Cardinal.{u}) (C X : Set (Point δ))
    (i : Point δ) (g : Point δ → ℕ) (τ : Cardinal.{u}) : Prop :=
  X ⊆ C ∩ Iio i ∧ UniformEdgeAt k X i g τ ∧
    ∀ V : Ideal (Point δ), CutLaw C i V →
      (V.Eventually X ↔ HasTrueCofinality (frame (horizontalRow k 0) V) (length τ))

theorem CutLaw.maximal_edge (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hm : τ ≤ omegaStep (omegaStep (k i))) :
    ∃ X g, MaximalEdgeAt k C X i g τ := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) h.ultra
  have hτ : τ.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  have hne : Order.succ (omegaStep (k i)) ≠ τ := fun e => hn ⟨i,e⟩
  obtain ⟨g,hg'⟩ := edge_sites_select (B := B) (χ := k i) (τ := τ)
  let Y := {j | j ∈ C ∩ Iio i ∧ EdgeSites B (k i) τ g j}
  have hY : Y ⊆ C ∩ Iio i := fun _ hj => hj.1
  have he (V : Ideal (Point δ)) (hv : CutLaw C i V) :
      V.Eventually Y ↔ HasTrueCofinality (frame (horizontalRow k 0) V) (length τ) := by
    constructor
    · intro h'
      exact (hv.of_edge_sites hk hp hc hg hi hs (hw i) hB hτ hne hm
        (g := g) (V.eventually_mono h' fun _ hj => hj.2)).1
    intro ht'
    obtain ⟨f,hf⟩ := hv.edge_sites hk hp hc hg hi hs (hw i) hB hτ hne hm ht'
      (hv.last_of_double hk hp hc hg hx hs hw hr hlt ht' hn hm)
    exact V.eventually_and hv.sites (V.eventually_mono hf fun j hj => hg' j ⟨f,hj⟩)
  have ha := h.accumulates hx.1 ((he U h).mpr ht)
  exact ⟨Y,g,hY,uniform_edge_of_sites hk hp hc hg hi hs (hw i) hB hτ hne hm
    hr hlt hY ha (fun _ hj => hj.2),he⟩

end InfinitaryCombinatorics.PCF
