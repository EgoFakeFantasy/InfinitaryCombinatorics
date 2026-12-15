import InfinitaryCombinatorics.PCF.UnnamedHeightEdge
import InfinitaryCombinatorics.PCF.TransposeExit

/-!
# A genuine last miss or an unnamed intermediate block

Every height test below is on the original ultrafilter. In particular
a last miss gives equality at *every* strictly higher height, not only
at the adjacent successor. No selectivity assumption is made.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

def SameLawLast (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (χ τ : Cardinal.{u}) : Prop :=
  ∃ g, HeightDiverges U g ∧ ∃ ν, χ < ν ∧ ν ≠ τ ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length ν) ∧
    ∀ f, (U.Eventually fun j => g j < f j) →
      HasTrueCofinality (frame (pairedRow k f) U) (length τ)

theorem CutLaw.same_law_edge (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    {m : ℕ} (hm : τ ≤ omegaStep^[m] (k i)) :
    SameLawLast k U (k i) τ ∨ UnnamedHeightEdge k U (k i) τ m := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  have hr' (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr' h.ultra
  have hτ : τ.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  have he : U.Eventually C := U.eventually_mono h.sites (fun _ hj => hj.1)
  rcases bad_height_boundary hk hp hw hr h.ultra he hlt hn ht with
    ⟨g,hd,hmiss,hh⟩|hns|⟨_,htr⟩
  · obtain ⟨ν,_,ht'⟩ := ultra_tcf_indexed (a := pairedRow k g)
      (fun j => finStep_regular (hk j) (g j)) h.ultra
    have hl := h.lower hc hg hi hs (fun j => finStep_regular (hk j) (g j))
      (fun j => lt_finStep_succ _ (g j)) ht'
    exact Or.inl ⟨g,hd,ν,hl,fun heq =>
      hmiss ((raw_height_iff hk hp h.ultra _ _).mpr (heq ▸ ht')),ht',
      fun f hf => (raw_height_iff hk hp h.ultra _ _).mp (hh f hf)⟩
  · exact Or.inr (h.unnamed_edge hk hp hc hg hi hs hw hτ hn hm hns)
  exact ((htr.past (hk i) (fun n _ hv => h.lower hc hg hi hs
    (fun j => finStep_regular (hk j) n) (fun _ => lt_finStep_succ _ n) hv) hs m).not_ge hm).elim

theorem CutLaw.last_of_double (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hm : τ ≤ omegaStep (omegaStep (k i))) :
    SameLawLast k U (k i) τ := by
  rcases h.same_law_edge hk hp hc hg hx hs hw hr hlt ht hn (m := 2) hm with
    ho|⟨l,hl,hl',ξ,he,_,_,_,hx,_⟩
  · exact ho
  have eq : l = 1 := by omega
  subst l
  exact (hx.not_ge (hm.trans_eq he.symm)).elim

end InfinitaryCombinatorics.PCF
