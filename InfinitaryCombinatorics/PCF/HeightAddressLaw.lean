import InfinitaryCombinatorics.PCF.MaximumFloorCut

/-!
# The countable atlas and the entire floor image have one last terminal cut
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

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
structure LastFloorCut (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (β : Point δ) : Prop where
  later : i < β
  countable : Order.cof (Iio β) = ℵ₀
  attained : AtTail (horizontalRow k 0) (floorImage k B R i) β τ
  full : RightmostCut (horizontalRow k 0) (floorImage k B R i) τ β
  bounded : τ < μ ∧ τ ∉ range (horizontalRow k 0)
  bounds : omegaSquareStep (k i) ≤ k β ∧ k β < τ

theorem FloorAtlas.maximum (h : FloorAtlas k B R T i τ F)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hB : JechSystem (rowArray k) B)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ) (hR : ∀ t ∈ R, (k t).IsSingular)
    (hU : CutLaw T i U) (hv : TerminalDefect k μ U τ) :
    ∃ β, LastFloorCut k μ B R i τ β ∧
      RightmostCut (horizontalRow k 0) (⋃ d, F d) τ β ∧
      AtTail (horizontalRow k 0) (⋃ d, F d) β τ := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hreg (t) : (horizontalRow k 0 t).IsRegular := rowArray_regular h0 (t,0)
  obtain ⟨a,ha⟩ := h.select
  obtain ⟨g,hs,_⟩ := ha a (fun _ _ => le_rfl)
  have hτ := h.preserve hs h0 hp hB hr ht hU hv
  have hu' := hU.ultra.pushforward g
  have hx : (U.pushforward g).Eventually ((⋃ d, F d) ∩ Ici i : Set (Point δ)) :=
    (U.pushforward g).eventually_mono (hs.large hU)
      fun _ hj => ⟨hj,h.beyond hu hk hc hg hR hj⟩
  have hm : OnSupport (horizontalRow k 0) ((⋃ d, F d) ∩ Ici i) τ :=
    ⟨_,hu',fun hn => (hu'.small_iff_not_eventually _).mp hn hx,hτ.value⟩
  obtain ⟨t,ht'⟩ := he _ hv.below
  obtain ⟨β,hβ,hy⟩ := hm.rightmost hv.missing hreg
    ⟨t,fun j hj => (ht'.trans_le (hg.monotone hj)).trans (base_lt_horizontalRow k 0 j)⟩
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hreg hU.ultra
  have hact := hy.at_tail hreg (fun j => (hp j).trans (base_lt_horizontalRow k 0 j))
    (unique_tcf _ hν' hv.value ▸ hν) hβ
  obtain ⟨V,hV,hv'⟩ := hact
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  have hs' := hc.singular hg hlim hu (hk β)
  have htV : TerminalDefect k μ V τ := ⟨hv.below,hv.missing,hv'⟩
  exact ⟨β,⟨hβ,hV.countable_trace h.countable
      (V.eventually_mono hV.sites fun _ hj => hj.1),⟨V,hV.enlarge h.sub_image,hv'⟩,
      h.rightmost_full h0 hp hB hr ht hg hs' hy,⟨hv.below,hv.missing⟩,
      ciSup_le (fun m => (hV.terminal_bands hu hk hc hg hs' htV hβ m).le),
      hV.lower hc hg hlim hs' hreg (base_lt_horizontalRow k 0) hv'⟩,
    hy,V,hV,hv'⟩

end InfinitaryCombinatorics.PCF
