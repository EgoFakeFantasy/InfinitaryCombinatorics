import InfinitaryCombinatorics.PCF.PrefixSpectrumClosure

/-!
# Finite height readings over a stationary self-address set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Both heights use the convention that zero is the first positive
successor. Realization uses a genuine tail law on S below i. -/
def TailRowLevel (k : Point δ → Cardinal.{u}) (S : Set (Point δ))
    (i : Point δ) (n m : ℕ) : Prop :=
  ∃ U, CutLaw S i U ∧ HasTrueCofinality (frame (pairedRow k (fun _ => n)) U)
    (length (finStep (k i) (m+1)))

/-- On a stationary family of fixed addresses, the prefix is covered
by its own terminal generator. There are no fixed finite row product
assumptions in this hypothesis. -/
structure SelfRowCap (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (S : Set (Point δ)) (d : ℕ) : Prop where
  plateau : TracePlateau k μ G S d
  system : JechSystem (rowArray k) G
  limit : ∀ i ∈ S, Order.IsSuccLimit i
  below : ∀ i ∈ S, horizontalRow k 0 i < μ
  cover : ∀ i ∈ S, ∀ j ∈ S, j < i → (j,0) ∈ G (horizontalRow k 0 i)

/-- Includes non-tail laws on the entire original prefix. -/
theorem SelfRowCap.bound (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (hn : d ≤ n)
    (ht : OnSupport (pairedRow k (fun _ => n)) (S ∩ Iio i) τ) :
    τ ≤ horizontalRow k 0 i := by
  obtain ⟨U,hu,hs,hv⟩ := ht
  have he := (hu.small_or_compl_small _).resolve_left hs
  exact pairedRow_le_of_generator hk hp h.system hu hv (U.eventually_mono he fun j hj =>
    h.system.transitive _ (j,0) (h.cover i hi j hj.1 hj.2) (h.plateau.tail j hj.1 n hn))

theorem SelfRowCap.finite_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (hn : d < n)
    (ht : OnSupport (pairedRow k (fun _ => n)) (S ∩ Iio i) τ)
    (hl : k i < τ) : ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  have hu := h.bound hk hp hi hn.le ht
  have he : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ (Nat.zero_le d |>.trans_lt hn))
  exact finite_level_of_row (h.plateau.singular _ hi) hl (hu.trans_lt he)
    (h.plateau.rows n _ (hu.trans_lt (h.below _ hi)) (ht.mono inter_subset_left))

theorem SelfRowCap.law_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hu : CutLaw S i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length τ)) :
    ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  refine h.finite_height hk hp hi hn
    ⟨U,hu.ultra,fun hh => (hu.ultra.small_iff_not_eventually _).mp hh hu.sites,ht⟩ ?_
  exact hu.lower hc hg (h.limit _ hi) (h.plateau.singular _ hi)
    (fun t => finStep_regular (hk t) n) (fun _ => lt_finStep_succ _ n) ht

end InfinitaryCombinatorics.PCF
