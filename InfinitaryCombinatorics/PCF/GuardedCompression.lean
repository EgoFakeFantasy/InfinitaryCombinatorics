import InfinitaryCombinatorics.PCF.GuardedMatrix

/-!
# All scheduled addresses stay at or above the source cut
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
theorem GuardedLabels.after (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular) (hj : j ∈ G n) : i ≤ j := by
  obtain ⟨V,hV,hv⟩ := (h.labels n _ hj).2.2
  have hlt := hV.lower hc hg hi hs (a := pairedRow k (fun _ => n))
    (fun t => rowArray_regular hk (t,n+1)) (fun t => lt_finStep_succ _ n) hv
  exact le_of_not_gt fun hj' => (finStep_lt (hg hj') hs (n+1)).not_ge hlt.le

theorem GuardedLabels.all_bands (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hm : τ ∉ range (horizontalRow k 0))
    (hf : FiniteRowPacket k (R ∩ Iio i) τ G)
    (hr : PersistentPacket k G Z γ τ) (m : ℕ) :
    omegaStep^[m] (k i) < γ := by
  have ht := hr.base_hits hf hk hp hw hm Subset.rfl hr.1
  induction m with
  | zero =>
    obtain ⟨n,_,s,hs',_,hx⟩ := ht 0 hr.2.1
    exact (hg.monotone (h.after hk hg hc hi hs hs')).trans_lt ((lt_omegaStep _).trans hx)
  | succ m ih =>
    obtain ⟨n,_,s,_,hlo,hup⟩ := ht _ ih
    rw [Function.iterate_succ_apply']
    exact (omegaStep_monotone hlo.le).trans_lt hup

end InfinitaryCombinatorics.PCF
