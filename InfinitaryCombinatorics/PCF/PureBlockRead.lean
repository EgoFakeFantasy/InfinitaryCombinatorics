import InfinitaryCombinatorics.PCF.CutBoundedTests
import InfinitaryCombinatorics.PCF.PureBlockIterate

/-!
# Actual pure rows over all final laws on the retained sites

Both sides use the same row generator. The pure cofinality
need not equal the terminal cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

def BlockScreen (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ χ α : Cardinal.{u})
    (j : Point δ) (n : ℕ) : Prop :=
  (j,n+1) ∈ B τ ∧ ∀ t,
    χ ≤ k t → finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
      α ≤ k t

theorem CutLaw.read_screen (h : CutLaw X i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) X ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hB : JechSystem (rowArray k) B) (hlt : τ < μ)
    {α : Cardinal.{u}} {n : ℕ} (he : ∀ j ∈ X, BlockScreen k B τ (k i) α j n)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    ν ≤ τ ∧ ∃ t, α ≤ k t ∧ finStep (k t) (n+1) = ν := by
  have he' : U.Eventually X := U.eventually_mono h.sites fun _ hj => hj.1
  have hle := pairedRow_le_of_generator hk hp hB h.ultra ht
    (U.eventually_mono he' fun j hj => (he j hj).1)
  obtain ⟨t,ht'⟩ := hr n ν (hle.trans_lt hlt) ⟨U,h.ultra,fun hn =>
    (h.ultra.small_iff_not_eventually _).mp hn he',ht⟩
  change finStep (k t) (n+1) = ν at ht'
  have hlo := h.lower hc hg hi hs (fun j => finStep_regular (hk j) n)
    (fun _ => lt_finStep_succ _ n) ht
  have hti : k i ≤ k t := le_of_not_gt fun hti =>
    (finStep_lt hti hs (n+1)).not_ge (hlo.le.trans_eq ht'.symm)
  refine ⟨hle,t,?_,ht'⟩
  by_contra hn
  apply h.ultra.1.not_eventually_false
  exact U.eventually_mono (U.eventually_and he' (pairedRow_generator hk hp hB h.ultra ht))
    fun j hj => hn ((he j hj.1).2 t hti (ht'.trans_le hle) (ht'.symm ▸ hj.2))

end InfinitaryCombinatorics.PCF
