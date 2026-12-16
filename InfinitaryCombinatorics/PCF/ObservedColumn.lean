import InfinitaryCombinatorics.PCF.PeakLimitIdentity

/-!
# Allow the source of an original finite row to differ from the stationary observing set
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
/-- S is used for observations, X for input. An input need not be a self
address or even a limit point, and X may fail to be stationary. -/
structure ObservedColumn (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (S X : Set (Point δ)) (d n : ℕ) : Prop where
  observer : SelfRowCap k μ G S d
  late : d < n
  rows : ∀ τ < μ, OnSupport (pairedRow k (fun _ => n)) X τ →
    τ ∈ range (pairedRow k (fun _ => n))
  cover : ∀ i ∈ S, ∀ j ∈ X, j < i → (j,n+1) ∈ G (horizontalRow k 0 i)

theorem ObservedColumn.restrict (h : ObservedColumn k μ G S X d n)
    (hy : Y ⊆ X) : ObservedColumn k μ G S Y d n :=
  ⟨h.observer,h.late,fun τ hv ht => h.rows τ hv (ht.mono hy),
    fun i hi j hj => h.cover i hi j (hy hj)⟩

theorem ObservedColumn.finite_height (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (ht : OnSupport (pairedRow k (fun _ => n)) (X ∩ Iio i) τ)
    (hl : k i < τ) : ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  have hb : τ ≤ horizontalRow k 0 i := by
    obtain ⟨U,hu,hs,hv⟩ := ht
    have he := (hu.small_or_compl_small _).resolve_left hs
    exact pairedRow_le_of_generator hk hp h.observer.system hu hv
      (U.eventually_mono he fun j hj => h.cover i hi j hj.1 hj.2)
  have he : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ ((Nat.zero_le d).trans_lt h.late))
  exact finite_level_of_row (h.observer.plateau.singular _ hi) hl (hb.trans_lt he)
    (h.rows _ (hb.trans_lt (h.observer.below _ hi)) (ht.mono inter_subset_left))

theorem TailRowLevel.mono (h : TailRowLevel k Y i n m)
    (hy : Y ⊆ X) : TailRowLevel k X i n m := by
  obtain ⟨U,hU,ht⟩ := h
  exact ⟨U,hU.enlarge hy,ht⟩

end InfinitaryCombinatorics.PCF
