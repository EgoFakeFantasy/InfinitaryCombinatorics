import InfinitaryCombinatorics.PCF.CountableCoupling
import InfinitaryCombinatorics.PCF.SelectorEscape

/-!
# Exact graph lifting over every thinning of the chosen heights

For a countably supported horizontal witness there is no need for a
uniform bound on list lengths. We may choose the height ultrafilter
within any common cofinal thinning, obtaining both the original and
the replacement coordinate from a single height.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ}

/-- The exact same pair of products as on a coupling, with both
sites obtained deterministically from a single natural number. -/
def GraphPacket (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (D : Ideal ℕ) (χ τ : Cardinal.{u}) (r : ℕ → I) : Prop :=
  D.IsUltrafilterDual ∧ D.pushforward r = U ∧
    CoupledPacket k F p U D χ τ (D.pushforward fun n => (r n,n))

/-- Exact criterion for a height law to be *choosable* in every
thinning, with a deterministic source site. The law may depend on
the thinning, while the packet, the cut and the horizontal witness
are fixed. -/
theorem UniformPacketCut.graph_iff (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    (∃ A : Set I, A.Countable ∧ U.Eventually A) ↔
      ∀ S ⊆ R, IsCofinal S → ∃ (D : Ideal ℕ) (r : ℕ → I), D.Eventually S ∧ GraphPacket k F p U D χ τ r := by
  constructor
  · rintro ⟨A,ha,he⟩ S hs hS
    let H (i : I) := {n ∈ S | rowArray k (packetCoord p i n) < χ}
    obtain ⟨D,W,r,hj,hh,hr⟩ := graph_coupling_of_countable hu ha he (H := H) (h.1.2 S hs hS)
    have hd : D.IsUltrafilterDual := hj.right ▸ hj.ultra.pushforward Prod.snd
    have hs' : D.Eventually S := by
      rw [← hj.right]
      exact W.eventually_mono hh fun _ hz => hz.1.1
    have heq := hj.of_graph (r := r) (W.eventually_mono hh fun _ hz => hz.2)
    refine ⟨D,r,hs',hd,hr,?_⟩
    rw [← heq]
    exact h.coupled hm hk hp hw hB hu hc ht (D.eventually_mono hs' (fun _ hn => hs hn)) hj
      (W.eventually_mono hh fun _ hz => hz.1.2)
  intro hv
  obtain ⟨_,_,_,_,hr,_⟩ := hv R Subset.rfl h.1.1
  exact countable_of_pushforward_nat hr

/-- In particular the height ultrafilter is free, and the
deterministic replacement really sees the prescribed cofinality. -/
theorem GraphPacket.read {r : ℕ → I} (h : GraphPacket k F p U D χ τ r)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) :
    (∀ g : I → ℕ, D.Eventually fun n => g (r n) < n) ∧
    D.Eventually (fun n => p (r n) n ∈ F n) ∧
    D.Eventually (fun n => finStep (k (p (r n) n)) (n+1) < χ) ∧
    (∀ ξ < χ, D.Eventually fun n => ξ < finStep (k (p (r n) n)) (n+1)) ∧
    HasTrueCofinality (frame (rowArray k)
      (D.pushforward fun n => (p (r n) n,n+1))) (length τ) :=
  ⟨h.2.2.above,h.2.2.project hk hp (fun n => p (r n) n) (D.eventually_of_forall fun _ => rfl)⟩

end InfinitaryCombinatorics.PCF
