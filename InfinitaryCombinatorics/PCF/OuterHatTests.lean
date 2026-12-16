import InfinitaryCombinatorics.PCF.OuterLeafLadder

/-!
# Cross-mode anchors point to the preceding outer station
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

/-- The test for a fixed n can be imposed on every inner ladder. The
index s is a genuine incident edge of the previously selected ladder f. -/
def priorHatTest (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (f : ℕ → Point δ) (n : ℕ) (l : Point δ) : Prop :=
  ∃ s, f s < l ∧ l < f (s+1) ∧
    ((f s,n+1) ∉ G (horizontalRow k 0 i) → (l,n+1) ∉ G (horizontalRow k 0 i))

theorem StrictBlockLadder.prior_pool (w : StrictBlockLadder k (E ∩ D) i a f c)
    (hc : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀)
    (hb : horizontalRow k 0 i < μ)
    (ha : ∀ j ∈ D, ∀ l ∈ E ∩ D, l < j → ∃ K, CutLaw E j K ∧ RowAnchor μ G l K) :
    ∃ X ⊆ E, X.Countable ∧ range (fun s => f (s+1)) ⊆ StrictLimitPoints X ∧
      ∀ n, {l ∈ X | ¬ priorHatTest k G i f n l}.Finite := by
  let T := range (fun s => f (s+1))
  have aux (j) (hj : j ∈ T) : Order.cof (Iio j) = ℵ₀ ∧
      ∃ K, CutLaw E j K ∧ ∀ t : ULift.{u} ℕ, K.Eventually (priorHatTest k G i f t.down) := by
    obtain ⟨s,rfl⟩ := hj
    have hs := w.increasing (Nat.lt_succ_self s)
    obtain ⟨K,hK,hr⟩ := ha _ (w.sites (s+1)).1.2 _ (w.sites s).1 hs
    refine ⟨hc _ (w.sites (s+1)).1.1,K,hK,fun t => ?_⟩
    have hh : K.Eventually fun l => (f s,t.down+1) ∉ G (horizontalRow k 0 i) →
        (l,t.down+1) ∉ G (horizontalRow k 0 i) := by
      by_cases h' : (f s,t.down+1) ∈ G (horizontalRow k 0 i)
      · exact K.eventually_of_forall fun _ h'' => False.elim (h'' h')
      have he := (hK.ultra.eventually_or_eventually_not
        (fun l => (l,t.down+1) ∈ G (horizontalRow k 0 i))).resolve_left
        (fun hp => h' (hr _ _ hb hp))
      exact K.eventually_mono he fun _ hh' _ => hh'
    exact K.eventually_mono (K.eventually_and (hK.finalSeg _ hs)
      (K.eventually_and hK.sites hh)) fun _ hp => ⟨s,hp.1,hp.2.1.2,hp.2.2⟩
  obtain ⟨X,hX,hc',ht,he⟩ := shared_cut_selection (range_nonempty _)
    (countable_range _) (fun t : ULift.{u} ℕ => priorHatTest k G i f t.down) aux
  exact ⟨X,hX,hc',ht,fun n => he ⟨n⟩⟩

end InfinitaryCombinatorics.PCF
