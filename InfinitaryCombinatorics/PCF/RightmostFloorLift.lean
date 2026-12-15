import InfinitaryCombinatorics.PCF.GuardedReceiverBounds

/-!
# The terminal image of all bounded floors has one attained countable upper cut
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
theorem ReceiverData.last_floor (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R)
    (hn : EscapingFloors k μ B R) :
    ∃ A ⊆ R, IsClub A ∧ ∀ i ∈ A, ∀ U τ, CutLaw A i U → TerminalDefect k μ U τ →
      ∃ β, LastFloorCut k μ B R i τ β ∧
        (∃ F T, FloorAtlas k B R T i τ F ∧
          RightmostCut (horizontalRow k 0) (⋃ d, F d) τ β ∧
          AtTail (horizontalRow k 0) (⋃ d, F d) β τ) ∧
        ∀ q, FloorSchedule q → ∃ G l Z, BoundedGuardedEdge k μ B R i τ β q G l Z := by
  obtain ⟨T,ht,hT,ha⟩ := h.uniform_atlas hd hu hk hc hg he hw hdm hRE hED hR
  obtain ⟨Y,hy,hY,hg'⟩ := h.guarded_edges hd hu hk hc hg he hw hdm hRE hED hR
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine ⟨T ∩ Y,inter_subset_left.trans ht,hT.inter hcf hY,fun i hi U τ hU hv => ?_⟩
  have htU := hU.enlarge inter_subset_left
  have hrU := htU.enlarge ht
  have htop := (hdm _ _ _ hrU hv).2.1
  have he' := hn _ _ _ hrU hv
  obtain ⟨F,hF,_⟩ := (ha i hi.1 τ hv.below htop hU.strict_limit.1).resolve_left he'
  have hs (j) (hj : j ∈ R) := hc.singular hg (h.limits j (hED (hRE hj))) hu (hk j)
  obtain ⟨β,hβ,hb,hb'⟩ := hF.maximum hu hk hc hg he h.system hRE htop hs htU hv
  refine ⟨β,hβ,⟨F,T,hF,hb,hb'⟩,fun q hq => ?_⟩
  obtain ⟨G,l,Z,hz⟩ := hg' i hi.2 U τ (hU.enlarge inter_subset_right) hv q hq
  exact ⟨G,l,Z,hz.bound hβ hu hk hc hg he h.system hq he'⟩

end InfinitaryCombinatorics.PCF
