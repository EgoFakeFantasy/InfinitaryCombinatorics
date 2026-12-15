import InfinitaryCombinatorics.PCF.ScreenLaw

/-!
# One cofinal support for all tail laws and all higher graphs

The ideal in the slab includes all points of each vertical tail
at all but boundedly many sites of the selected support. Neither a
filter on one graph nor a product of two ultrafilters suffices.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

/-- One and the same g diverges modulo the bounded ideal on X and
is the last miss on every extension. The whole region strictly above
it carries a scale before passing to any ultrafilter. -/
def UniformEdgeAt (k : Point δ → Cardinal.{u}) (X : Set (Point δ))
    (i : Point δ) (g : Point δ → ℕ) (τ : Cardinal.{u}) : Prop :=
  StableTerminal k X i τ ∧ ∃ h : ∃ j, j < i,
    HeightDiverges (cutWindow X i h) g ∧
    HasTrueCofinality (frame (rowArray k)
      (heightSlab (cutWindow X i h) (fun j n => (j,n+1)) (fun j => g j+1))) (length τ) ∧
    ∀ V : Ideal (Point δ), V.IsUltrafilterDual → (cutWindow X i h).Le V →
      (∃ ν, k i < ν ∧ ν ≠ τ ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length ν)) ∧
      ∀ f : Point δ → ℕ, (V.Eventually fun j => g j < f j) →
        HasTrueCofinality (frame (pairedRow k f) V) (length τ)

theorem uniform_edge_of_sites
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ) (hX : X ⊆ C ∩ Iio i) (hx : i ∈ StrictLimitPoints X)
    (he : ∀ j ∈ X, EdgeSites B (k i) τ g j) :
    UniformEdgeAt k X i g τ := by
  let K := cutWindow X i hx.1
  have hk' : K.IsProper := strict_cut_proper hx
  have hz (V : Ideal (Point δ)) (hv : V.IsUltrafilterDual) (hl : K.Le V) :=
    cutWindow.law hv hl hX
  have hy (V : Ideal (Point δ)) (hv : V.IsUltrafilterDual) (hl : K.Le V) :=
    (hz V hv hl).1.of_edge_sites hk hp hc hg hi hs hw hB hτ hn hm
      (V.eventually_mono (hz V hv hl).2 he)
  have ht (V : Ideal (Point δ)) (hv : V.IsUltrafilterDual) (hl : K.Le V) :=
    (hy V hv hl).1
  have htrue := tcf_of_all_extensions (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0))
    (fun j => (hp j).trans (base_lt_horizontalRow k 0 j)) hk' ht
  refine ⟨⟨fun _ hj => (hX hj).2,hx,hx.1,hk',htrue,ht⟩,hx.1,?_,?_,?_⟩
  · intro n
    apply heightSlab.descend
    intro V hv hl
    have hsite := V.eventually_mono (hz V hv hl).1.sites (fun _ hj => hj.1)
    exact HeightDiverges.of_last_bad (constants_missing hk hp hr hv hsite hlt)
      (hy V hv hl).2 hv n
  · apply heightSlab.tcf_of_graphs (rowArray_regular hk) (rowArray_progressive hk hp) hk' hB
    exact fun V hv hl f hf => (hy V hv hl).2.2 f hf
  intro V hv hl
  have hmiss := (hy V hv hl).2
  refine ⟨?_,fun f hf => (raw_height_iff hk hp hv _ _).mp (hmiss.2 f hf)⟩
  obtain ⟨ν,_,ht'⟩ := ultra_tcf_indexed (a := pairedRow k g)
    (fun j => finStep_regular (hk j) (g j)) hv
  have hlo := (hz V hv hl).1.lower hc hg hi hs
    (fun j => finStep_regular (hk j) (g j)) (fun j => lt_finStep_succ _ (g j)) ht'
  exact ⟨ν,hlo,fun heq => hmiss.1 ((raw_height_iff hk hp hv _ _).mpr (heq ▸ ht')),ht'⟩

end InfinitaryCombinatorics.PCF
