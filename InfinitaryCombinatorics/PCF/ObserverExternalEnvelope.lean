import InfinitaryCombinatorics.PCF.ObserverExternalValues

/-!
# Select the maximizing external readings, without assuming numerical monotonicity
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
structure ObservedEnvelope (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ)) (d : ℕ)
    (i : Point δ) (τ : Cardinal.{u}) (p : ℕ → ℕ) (x : ℕ → Point δ) : Prop where
  readings : PeakReadings k μ G H p i τ x
  choice : ∀ r, p r ∈ observedHeights k G E S (d+r+1)
  maximum : ∀ r, ObservedMaximum k G E i (d+r+1) (finStep (k (x r)) (p r+1))
  original : ∀ r, finStep (k (x r)) (p r+1) ∈ range (pairedRow k (fun _ => d+r+1))

/-- Select by cardinal response, not by row number. The selector may
depend on the cut, but the finite menus and the observers do not. -/
theorem ObserverCut.envelope (h : ObserverCut k μ G E S H d t i τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ p x, ObservedEnvelope k μ G E S H d i τ p x := by
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨U,hU,w,hw⟩ := h.values h0
  have hl (r : ℕ) : d < d+r+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  choose p hm hmax using fun r => Set.exists_max_image _ w
    (h.atlas.finite _ (hl r)) (h.atlas.active _ (hl r))
  obtain ⟨x,hr⟩ := (h.atlas.grid hm).read h0 hp h.limit h.below h.terminal
  have hpeak (r : ℕ) :
      ObservedMaximum k G E i (d+r+1) (finStep (k (x r)) (p r+1)) := by
    have he : w (p r) = finStep (k (x r)) (p r+1) :=
      unique_tcf _ (hw (p r)) (hr.row r U hU)
    rw [← he]
    exact h.maximum hu hk hg hc (hl r) hU hw (hm r) (hmax r)
  refine ⟨p,x,hr,hm,hpeak,?_⟩
  intro r
  obtain ⟨W,hW,ht⟩ := (hpeak r).tail
  exact (h.atlas.source _ (hl r)).rows _ ((hr.le h0 hp r).trans_lt h.below)
    ⟨W,hW.ultra,fun hh => (hW.ultra.small_iff_not_eventually _).mp hh
      (W.eventually_mono hW.sites fun _ hj => hj.1),ht⟩

end InfinitaryCombinatorics.PCF
