import InfinitaryCombinatorics.PCF.SlopeFrontier

/-!
# Obtaining both slab bases from the actual original rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

/-- The high row readings are in the receiving omega block, without
requiring a single receiving address or an extra pseudopower bound. -/
def SlopeBlock (k : Point δ → Cardinal.{u}) (t : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) : Prop :=
  ∃ b, ∀ n ≥ b, ∃ s, c (n+1) = finStep (k s) (a+n+1) ∧ horizontalRow k 0 s = horizontalRow k 0 t

theorem FirstGapLadder.block_of_endpoint (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (ht : horizontalRow k 0 t < μ)
    (he : c 0 = horizontalRow k 0 t ∨ GapAnchor k t a c) : SlopeBlock k t a c := by
  rcases he with h0|⟨s,_,_,b,_,hs,hb⟩
  · refine ⟨1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨_,s,_,hs,hv⟩ := p.same_block h.aleph h.strict ht h0 m
      exact ⟨s,hs,hv.trans h0⟩
  exact ⟨b,fun n hn => ⟨s,hb n hn,hs⟩⟩

theorem FirstGapLadder.fast_basis (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) :
    SlabBasis (rowArray k) (fastHeights a) ((Ideal.finiteSet ℕ).pushforward e) G (c 0) := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  refine ⟨Ideal.finiteSet_isProper.pushforward _,hr,hp,h.system,
    fun V hv he => ⟨hv,hr,hp,h.system,?_,fun ν hν => ?_⟩⟩
  · apply he
    obtain ⟨b,hb⟩ := (p.slot_screen h 0).1
    refine slope_tail ⟨b,fun x hx => ?_⟩
    obtain ⟨d,hd⟩ := h.system.block_agreement h.aleph h.size h.vertical (c 0) (e x)
    exact ⟨d,fun n hn => (hd (e x) rfl _ (hn.trans (Nat.le_add_left n a))).mpr (hb x hx)⟩
  exact he _ (slope_tail (p.station_first h hν))

theorem FirstGapLadder.slow_basis (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hf : SlopeBlock k t a c) :
    SlabBasis (rowArray k) (fastStations e a) ((Ideal.finiteSet ℕ).pushforward e)
      G (horizontalRow k 0 t) := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  refine ⟨Ideal.finiteSet_isProper.pushforward _,hr,hp,h.system,
    fun V hv he => ⟨hv,hr,hp,h.system,?_,fun ν hν => ?_⟩⟩
  · apply he
    obtain ⟨b,hb⟩ := hf
    obtain ⟨d,hd⟩ := h.system.block_agreement h.aleph h.size h.vertical (horizontalRow k 0 t) t
    refine slope_tail ⟨max b d,fun y hy => ?_⟩
    obtain ⟨s,hs,hs'⟩ := hb y (le_of_max_le_left hy)
    have hω : omegaStep (k s) = omegaStep (k t) := Order.succ_injective hs'
    have hs0 : (s,0) ∈ G (horizontalRow k 0 t) := (h.system.generates _).fiber hr hp hs'
    have hs1 := (hd s hω _ ((le_of_max_le_right hy).trans (Nat.le_add_left y a))).mpr hs0
    obtain ⟨m,hm⟩ := (p.slot_screen h (y+1)).1
    refine ⟨m,fun x hx => ?_⟩
    rw [fastStations,Function.leftInverse_invFun p.increasing.injective y]
    apply h.system.transitive _ _ hs1
    have hmem := hm x hx
    rw [hs] at hmem
    exact hmem
  apply he
  by_cases hn : ν = omegaStep (k t)
  · have hnone : ¬ Possible (rowArray k) ν :=
      fun hh => (omegaStep_singular (h.aleph t)).not_isRegular (hn ▸ hh.1)
    rw [h.system.empty _ hnone]
    exact ((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => ⟨0,fun _ _ hh => hh⟩
  obtain ⟨b,hb⟩ := p.height_first h ((Order.lt_succ_iff.mp hν).lt_of_ne hn)
  refine slope_tail ⟨b,fun x hx => ?_⟩
  simpa only [fastStations,Function.leftInverse_invFun p.increasing.injective x] using hb x hx

end InfinitaryCombinatorics.PCF
