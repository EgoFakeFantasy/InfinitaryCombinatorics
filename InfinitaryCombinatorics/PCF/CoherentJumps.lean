import InfinitaryCombinatorics.PCF.PacketLimitCuts

/-!
# The prefix maximum is true on one nested tail ideal

For every extension of the actual nested ideal we get the
same terminal value, with the same source and output windows.
No countable intersection of stationary sets is required.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def CoherentAt (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (E T : Set (Point δ)) (S : ℕ → Set (Point δ)) (p q : ℕ → ℕ)
    (ε : Point δ) (A : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∃ hi : ∃ t, t < i, ∃ hs : Antitone S,
    let J := packetTail S A i hi hs
    J.IsProper ∧ PrefixTop k (E ∩ Ioi ε) i τ ∧
      HasTrueCofinality (frame (horizontalRow k 0) J) (length τ) ∧
      ∀ U : Ideal (Point δ), U.IsUltrafilterDual → J.Le U →
        CutLaw (T ∩ A) i U ∧ HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
        (horizontalRow k 0 i < τ → WindowExits k U i p q τ 1) ∧
        (τ < μ → τ ∉ range (horizontalRow k 0) →
          omegaSquareStep (k i) < τ ∧ ∀ a, WindowExits k U i p q τ a)

theorem StationaryPackets.coherent (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hi : ε < i) (hχ : (k i).IsSingular) (hb : omegaStep (k i) < μ)
    (hx : ∀ n, i ∈ StrictLimitPoints (S n ∩ A)) :
    ∃ τ, CoherentAt k μ E T S p q ε A i τ := by
  let hi' : ∃ t, t < i := ⟨ε,hi⟩
  let J := packetTail S A i hi' h.nested
  have hJ : J.IsProper := packetTail.proper hx
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hlaw (U : Ideal (Point δ)) (hU : U.IsUltrafilterDual) (hl : J.Le U) (n) :
      CutLaw (S n) i U := (packetTail.laws hU hl n).enlarge inter_subset_left
  obtain ⟨V,hV,hle⟩ := exists_ultrafilterDual_ideal_extending _ hJ
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed hr hV
  have htop := h.maximum hk hp hw hB hP hs (hlaw V hV hle) hi ht
  have same (U : Ideal (Point δ)) (hU : U.IsUltrafilterDual) (hl : J.Le U) :
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed hr hU
    have he := (h.maximum hk hp hw hB hP hs (hlaw U hU hl) hi hv).unique htop
    exact he ▸ hv
  refine ⟨τ,hi',h.nested,hJ,htop,tcf_of_all_extensions hr hp' hJ same,?_⟩
  intro U hu hl
  have hU := hlaw U hu hl
  have hτ := same U hu hl
  exact ⟨(packetTail.laws hu hl 0).enlarge (fun _ hj => ⟨hs hj.1,hj.2⟩),hτ,
    h.initial_exit hm hk hp hg hc hw hB hP hs hU hi hχ hτ hb,
    h.square_exit hm hk hp hg hc hw hB hP hs hU hi hχ hτ⟩

end InfinitaryCombinatorics.PCF
