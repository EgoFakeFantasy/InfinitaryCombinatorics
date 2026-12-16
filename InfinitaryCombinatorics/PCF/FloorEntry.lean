import InfinitaryCombinatorics.PCF.FloorFibre

/-!
# Hitting the minimum at every fast enough fixed height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem FirstGapLadder.floor_ends (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hρ : ρ < c 0) :
    K.Eventually fun j => ∃ m : ℕ, ∀ n ≥ m, (j,n+1) ∉ G ρ := by
  obtain ⟨b,hb⟩ := p.station_first h hρ
  apply he
  refine slope_tail ⟨b,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := hb x hx
  refine ⟨a+u,fun n hn => ?_⟩
  simpa only [Nat.add_sub_of_le (show a ≤ n by omega)] using hu (n-a) (by omega)

theorem FirstGapLadder.floor_enters (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : SlopeBlock k t a c) :
    ∃ b, ∀ m ≥ b, K.Eventually fun j => (j,m+1) ∈ G (horizontalRow k 0 t) := by
  have ent : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      ∃ m, ∀ n ≥ m, fastStations e a j n ∈ G (horizontalRow k 0 t) :=
    heightSlab.descend fun V hv hl => ((p.slow_basis h hb).traps V hv hl).enter
  obtain ⟨b,hb'⟩ := ladder_test_tail ent
  refine ⟨a+b,fun m hm => he _ ?_⟩
  obtain ⟨u,hu⟩ := hb' (m-a) (by omega)
  apply slope_tail
  refine ⟨u,fun x hx => ?_⟩
  simpa only [fastStations,Function.leftInverse_invFun p.increasing.injective (m-a),
    Nat.add_sub_of_le (show a ≤ m by omega)] using hu x hx

theorem RectangleFloor.le_receiver (q : RectangleFloor k K ρ (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hb : SlopeBlock k t a c) :
    ρ ≤ horizontalRow k 0 t := by
  obtain ⟨b,hb'⟩ := p.floor_enters h he hb
  have hn : ¬ (rowRectangle K).Small (G (horizontalRow k 0 t)) := by
    rintro ⟨n,hn⟩
    exact q.proper.not_eventually_false
      (K.eventually_mono (K.eventually_and hn (hb' (b+n) (by omega)))
        fun _ hh => hh.1 _ (by omega : n < b+n+1) hh.2)
  obtain ⟨W,hw,hl,hh⟩ := (SetIdeal.positive_iff_ultra _ _).mp hn
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (rowArray_regular h.aleph) hw
  exact (q.minimum.2 (show ξ ∈ rectangleValues k K from ⟨W,hw,hl,ht⟩)).trans
    (h.system.tcf_le_of_mem hw ht hh)

end InfinitaryCombinatorics.PCF
