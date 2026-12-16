import InfinitaryCombinatorics.PCF.ObserverGateClub

/-!
# Force a prescribed observer response onto its own disjoint cell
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
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem ObserverAtlas.avoid_lower (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hU : CutLaw (terminalFloor k G E n) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k i) (m+1))))
    (hq : q ∈ observedHeights k G E S n) (hlt : q < m) :
    U.Eventually fun j => ¬ observerGate k G H n q j := by
  rcases hU.ultra.eventually_or_eventually_not (observerGate k G H n q) with he | he
  · have hle := pairedRow_le_of_generator hk hp h.observer.system hU.ultra ht
      (U.eventually_mono (U.eventually_and he hU.sites)
        fun _ hj => h.at_gate hn hq hi hg hj.1 hj.2.2)
    exact ((finStep_strictMono _ (Nat.succ_lt_succ hlt)).not_ge hle).elim
  exact he

/-- Every tail law realizing m, not just some choice of witness, uses
the m-cell. A smaller gate would put it in a lower generator. -/
theorem ObserverAtlas.concentrate (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hU : CutLaw (terminalFloor k G E n) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k i) (m+1)))) :
    CutLaw (observerCell k G E S H n m) i U := by
  have avoid (a : ℕ) : U.Eventually fun j => ∀ q < a, q < m →
      q ∈ observedHeights k G E S n → ¬ observerGate k G H n q j := by
    induction a with
    | zero => exact U.eventually_of_forall fun _ _ hq => (Nat.not_lt_zero _ hq).elim
    | succ a ih =>
      have aux : U.Eventually fun j => a < m → a ∈ observedHeights k G E S n →
          ¬ observerGate k G H n a j := by
        by_cases hx : a < m ∧ a ∈ observedHeights k G E S n
        · exact U.eventually_mono (h.avoid_lower hk hp hn hi hg hU ht hx.2 hx.1) fun _ hh _ _ => hh
        exact U.eventually_of_forall fun _ ha he => (hx ⟨ha,he⟩).elim
      refine U.eventually_mono (U.eventually_and ih aux) ?_
      intro j hj q hq
      rcases (Nat.le_of_lt_succ hq).eq_or_lt with rfl|hlt
      · exact hj.2
      exact hj.1 q hlt
  have he := pairedRow_generator hk hp h.observer.system hU.ultra ht
  refine ⟨hU.ultra,U.eventually_mono (U.eventually_and hU.sites (U.eventually_and he (avoid m))) ?_,
    hU.finalSeg⟩
  intro j hj
  exact ⟨⟨hj.1.1,⟨i,hi,hj.1.2,hj.2.1⟩,fun q hq hgate =>
    le_of_not_gt fun hlt => hj.2.2 q hlt hlt hq hgate⟩,hj.1.2⟩

end InfinitaryCombinatorics.PCF
