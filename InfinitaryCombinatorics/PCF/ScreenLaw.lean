import InfinitaryCombinatorics.PCF.CutScreen

/-!
# A common large set on which the last failure is pointwise

All heights strictly above g pass the screen simultaneously.
The set is chosen once, before quantifying over other tail laws.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

def EdgeSites (B : Cardinal.{u} → Set (Point δ × ℕ))
    (χ τ : Cardinal.{u}) (g : Point δ → ℕ) (j : Point δ) : Prop :=
  LabelScreen B χ τ (j,0) ∧ ¬ LabelScreen B χ τ (j,g j+1) ∧
    ∀ n > g j, LabelScreen B χ τ (j,n+1)

theorem CutLaw.edge_sites (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : SameLawLast k U (k i) τ) :
    ∃ g, U.Eventually (EdgeSites B (k i) τ g) := by
  obtain ⟨g,_,ν,_,hne,hν,hh⟩ := hl
  have hr := h.screen_iff hk hp hc hg hi hs hw hB hτ hn hm
  refine ⟨g,U.eventually_and ((hr (fun _ => 0)).mpr ht) (U.eventually_and ?_ ?_)⟩
  · exact (h.ultra.eventually_or_eventually_not
      (fun j => LabelScreen B (k i) τ (j,g j+1))).resolve_left
        (fun he => hne (unique_tcf _ hν ((hr (fun j => g j+1)).mp he)))
  exact above_graphs_eventually (D := fun j n => LabelScreen B (k i) τ (j,n+1))
    (fun f hf => (hr (fun j => f j+1)).mpr (hh f hf))

theorem CutLaw.of_edge_sites (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (he : U.Eventually (EdgeSites B (k i) τ g)) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
    LastMissingHeight (rowArray k) (fun j n => (j,n+1)) U τ g := by
  have hr := h.screen_iff hk hp hc hg hi hs hw hB hτ hn hm
  refine ⟨(hr (fun _ => 0)).mp (U.eventually_mono he fun _ hj => hj.1),?_,?_⟩
  · intro ht
    have hem := (hr (fun j => g j+1)).mpr ((raw_height_iff hk hp h.ultra _ _).mp ht)
    exact h.ultra.1.not_eventually_false
      (U.eventually_mono (U.eventually_and he hem) fun _ hj => hj.1.2.1 hj.2)
  intro f hf
  exact (raw_height_iff hk hp h.ultra _ _).mpr ((hr (fun j => f j+1)).mp
    (U.eventually_mono (U.eventually_and he hf) fun _ hj => hj.1.2.2 _ hj.2))

end InfinitaryCombinatorics.PCF
