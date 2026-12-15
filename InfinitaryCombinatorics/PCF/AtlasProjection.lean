import InfinitaryCombinatorics.PCF.PanelCountableCut

/-!
# Apply a single preselected map to any law realizing the defect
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
def CountableProjection (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (g : Point δ → Point δ) : Prop :=
  ∃ l, i < l ∧ Order.cof (Iio l) = ℵ₀ ∧ CutLaw univ l (U.pushforward g) ∧
    TerminalDefect k μ (U.pushforward g) τ ∧ omegaSquareStep (k i) ≤ k l ∧ k l < τ

theorem FloorAtlas.project (h : FloorAtlas k B R T i τ F) (hs : AtlasMap k B T i F g)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hB : JechSystem (rowArray k) B)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ) (hR : ∀ t ∈ R, (k t).IsSingular)
    (hU : CutLaw T i U) (hv : TerminalDefect k μ U τ) :
    CountableProjection k μ i U τ g := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hd := h.preserve hs h0 hp hB hr ht hU hv
  have hV := hU.ultra.pushforward g
  have hH := hs.large hU
  obtain ⟨x,hx⟩ := terminal_fixed_cut hV h0 hg he hd
    ((U.pushforward g).eventually_mono hH fun _ hy => (h.true_value hy).1)
  have hlo : i < x := by
    by_contra hn
    exact hV.1.not_eventually_false
      ((U.pushforward g).eventually_mono ((U.pushforward g).eventually_and hx.sites hH)
        fun _ hj => hn ((h.beyond hu hk hc hg hR hj.2).trans_lt hj.1.2))
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ hx.strict_limit
  have hsing := hc.singular hg hl hu (hk x)
  exact ⟨x,hlo,hx.countable_trace h.countable hH,hx,hd,
    ciSup_le (fun m => (hx.terminal_bands hu hk hc hg hsing hd hlo m).le),
    hx.lower hc hg hl hsing (fun t => rowArray_regular h0 (t,0))
      (base_lt_horizontalRow k 0) hd.value⟩

end InfinitaryCombinatorics.PCF
