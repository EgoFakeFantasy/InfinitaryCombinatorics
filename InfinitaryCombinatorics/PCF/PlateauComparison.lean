import InfinitaryCombinatorics.PCF.RisingTest

/-!
# A lower bound for every law, including countable cuts

There is no regularity condition on the cofinality of the cut
beyond being a limit. The threshold is kept fixed on the source
trace. This is not a lower bound for an arbitrary unthinned law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.pure_le_terminal (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hU : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    {m : ℕ} (hm : d ≤ m)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    ν ≤ τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hB.generates τ).comap (fun j => (j,0)) (rowArray_regular hk) hp'
  have he : U.Eventually (fun j => (j,0) ∈ B τ) :=
    (hU.ultra.small_or_compl_small _).resolve_left (ultra_generator hr hp' hg hU.ultra ht)
  exact pairedRow_le_of_generator hk hp hB hU.ultra hv
    (U.eventually_mono (U.eventually_and hU.sites he) fun j hj =>
      hB.transitive _ (j,0) hj.2 (h.tail j hj.1.1 m hm))

theorem TracePlateau.lower (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hi : Order.IsSuccLimit i)
    (hU : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    horizontalRow k 0 i ≤ τ := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht ▸ hν
  change Order.succ (omegaStep (k i)) ≤ τ
  apply Order.succ_le_of_lt
  refine lt_of_le_of_ne ?_ fun he => (omegaStep_singular (h0 i)).not_isRegular (he.symm ▸ hτ)
  by_contra! hn
  obtain ⟨n,hn⟩ := below_omegaStep hn
  let m := max n d
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (h0 j) m) hU.ultra
  have hge := hU.pure hm h0 hb hc hg hi (hc.singular hg hi hu (hk i)) h.rows m hρ
  have hle := h.pure_le_terminal h0 hp hB hU ht (le_max_right _ _) hρ
  exact hn.not_ge (((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_left n d))).trans (hge.trans hle))

/-- No choice of tail ultrafilter gives the cut's nominal value
or anything smaller. This statement is about the specific E. -/
def AboveTrace (k : Point δ → Cardinal.{u}) (E : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ U, CutLaw E i U → ∀ τ,
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
      horizontalRow k 0 i < τ

end InfinitaryCombinatorics.PCF
