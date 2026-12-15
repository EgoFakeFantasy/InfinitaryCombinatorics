import InfinitaryCombinatorics.PCF.SkewPacketExit

/-!
# Reading actual finite-row ultrapowers on the terminal ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem StationaryPackets.read (h : StationaryPackets k B E S p q ε)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hj : j ∈ E ∩ Ioi ε) (hji : j < i)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (n : ℕ) (hn : d ≤ n) :
    ∃ m ≥ p n, m ≤ q n ∧ ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν) ∧
        (j,p n+1) ∈ B ν := by
  obtain ⟨m,hm,hq,he⟩ := h.select hU hj hji n
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun t => finStep_regular (hk t) m) (hU 0).ultra
  have hl := hP.pure_le_terminal hk hp hB ((hU 0).enlarge hs) ht
    ((hn.trans (h.rise n)).trans hm) hv
  refine ⟨m,hm,hq,ν,hl,hv,?_⟩
  have hm' := pairedRow_generator hk hp hB (hU 0).ultra hv
  by_contra hn'
  exact (hU 0).ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and he hm') fun t ht' =>
      hn' (hB.transitive ν (t,m+1) ht'.2 ht'.1))

def WindowExits (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ)) (i : Point δ)
    (p q : ℕ → ℕ) (τ : Cardinal.{u}) (a : ℕ) : Prop :=
  ∃ b, ∀ n ≥ b, ∃ m ≥ p n, m ≤ q n ∧ ∃ ν ≤ τ,
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν) ∧
      finStep (omegaStep^[a] (k i)) (m+1) ≤ ν

end InfinitaryCombinatorics.PCF
