import InfinitaryCombinatorics.PCF.SeparatedFloorLaw

/-!
# The original large sets supply departures above every earlier floor and cardinal bound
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
theorem ExactPanel.escape_names (h : ExactPanel k μ B R i U τ V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hU : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hn : ¬ OnOneFloor k B R i τ) :
    ∃ g α, NamedProjection k μ i U τ b g α := by
  rcases h.selection hU with heq|⟨g,hg'⟩
  · exfalso
    apply hU.1.not_eventually_of_forall_not _ (U.eventually_and heq h.anchored)
    rintro j ⟨hj,C,hs,w,hw,hv,_⟩
    exact hn ⟨w,V j,hv.enlarge (hw.sub_floor hs),hj ▸ h.value j⟩
  exact ⟨g,h.project hu hk hc hg he hU ht hg'⟩

theorem NamedProjection.open_band (h : NamedProjection k μ i U τ b g α)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hξ : ν < k α) :
    U.Eventually fun j => ν < k (g j) ∧ horizontalRow k 0 (g j) < k α := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ h.cut.strict_limit
  have hsing := hc.singular hg hl hu (hk α)
  obtain ⟨t,ht,ht'⟩ := hc α hl ν hξ
  change (U.pushforward g).Eventually fun t => ν < k t ∧ horizontalRow k 0 t < k α
  exact (U.pushforward g).eventually_mono
    ((U.pushforward g).eventually_and h.cut.sites (h.cut.finalSeg t ht))
    fun _ hj => ⟨ht'.trans (hg hj.2),
      hsing.isSuccLimit.succ_lt (h.cut.terminal_gap hu hk hg hsing h.value hj.1.2)⟩

theorem ExactPanel.departures (h : ExactPanel k μ B R i U τ V b)
    (hy : NamedProjection k μ i U τ b g α)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hx : AllSlabsLow k B R i τ)
    (d m : ℕ) (hξ : ν < k α) :
    U.Eventually fun j => ν < k (g j) ∧
      ∃ w, FloorDeparture k B R i τ d m α w (V j) (g j) := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF,_⟩ := hx d
  apply U.eventually_mono (U.eventually_and (hy.open_band hu hk hc hg hξ)
    (U.eventually_and (hF.missed h0 hp hB hU ht.value) (U.eventually_and h.anchored
      (U.eventually_and hy.names (h.exits m)))))
  rintro j ⟨⟨hj,hb⟩,hm,⟨C,hs,w,hp',hv,ha⟩,⟨hc',_⟩,hr⟩
  refine ⟨hj,w,ha.depart h0 hp hw hB ht.below hs hp' hv hF hm ?_ hb hy.bounds.2 hr⟩
  exact hc' ▸ h.value j

end InfinitaryCombinatorics.PCF
