import InfinitaryCombinatorics.PCF.UniformJumpWindows

/-!
# Synchronizing jumps at arbitrary limit cuts

The terminal ultrafilter is unchanged over all finite block
tests. In the missing-value case this forces the full omega-square
gap even at cuts of countable cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem WindowExits.threshold {a : ℕ} (h : WindowExits k U i p q τ a) :
    omegaStep^[a] (k i) < τ := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨m,_,_,ν,hle,_,hlo⟩ := hb b le_rfl
  exact (lt_finStep_succ _ m).trans_le (hlo.trans hle)

theorem StationaryPackets.initial_exit (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i) (hχ : (k i).IsSingular)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hb : omegaStep (k i) < μ) (hg' : horizontalRow k 0 i < τ) :
    WindowExits k U i p q τ 1 := by
  apply h.exits hm hk hp hg hc hw hB hP hs hU hi hχ ht 1 (Or.inr hb)
  intro b hl t he heq
  have : b = 0 := by omega
  subst b
  exact hg'.ne ((congrArg Order.succ he).symm.trans heq)

theorem StationaryPackets.square_exit (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i) (hχ : (k i).IsSingular)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hlt : τ < μ) (hn : τ ∉ range (horizontalRow k 0)) :
    omegaSquareStep (k i) < τ ∧ ∀ a, WindowExits k U i p q τ a := by
  have hall (a) := h.exits hm hk hp hg hc hw hB hP hs hU hi hχ ht a (Or.inl hlt)
    (fun _ _ t _ he => hn ⟨t,he⟩)
  refine ⟨?_,hall⟩
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (hU 0).ultra
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  have hω : ℵ₀ < τ := (hk i).trans_lt (hall 0).threshold
  let a (m : ULift.{u} ℕ) := omegaStep^[m.down] (k i)
  have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0,hτ.cof_ord] using hω)
    (fun m => (hall m.down).threshold)
  exact lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup

end InfinitaryCombinatorics.PCF
