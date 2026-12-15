import InfinitaryCombinatorics.PCF.FiniteTailCeiling

/-!
# Same-law substitution at a prescribed finite row height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Compose one genuine inner witness per supporting point, keeping the
outer law exactly as given. The input support at each inner point is S,
not the potentially much smaller outer support A. -/
theorem CutLaw.substitute_height (hU : CutLaw A i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (ha : ∀ j ∈ A, TailRowLevel k S j n m)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length τ)) :
    ∃ W, CutLaw S i W ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length τ) := by
  let a := pairedRow k (fun _ => n)
  have hr (j) : (a j).IsRegular := finStep_regular (hk j) n
  have hx (j) : ∃ W : Ideal (Point δ), ∃ ρ, W.IsUltrafilterDual ∧
      HasTrueCofinality (frame a W) (length ρ) ∧
      (j ∈ A → CutLaw S j W ∧ ρ = finStep (k j) (m+1)) := by
    by_cases hj : j ∈ A
    · obtain ⟨W,hW,hw⟩ := ha j hj
      exact ⟨W,_,hW.ultra,hw,fun _ => ⟨hW,rfl⟩⟩
    exact ⟨_,_,Ideal.excludePoint_isUltrafilterDual j,principal_tcf a hr j,
      fun hh => (hj hh).elim⟩
  choose V b hV hv hb using hx
  have hb' (j) : (b j).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr (hV j)
    exact unique_tcf _ hρ' (hv j) ▸ hρ
  have hm (j) : (pairedRow k (fun _ => m) j).IsRegular := finStep_regular (hk j) m
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hm hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  have ht' := tcf_of_eventual_eq hm hb' hU.ultra.1 hτ
    (U.eventually_mono hU.sites fun j hj => (hb j hj.1).2.symm) ht
  refine ⟨U.fubini V,⟨hU.ultra.fubini _ hV,?_,?_⟩,
    fubini_tcf hr (fun j => (hp j).trans (lt_finStep_succ _ n)) V hV hv hU.ultra ht'⟩
  · exact U.eventually_mono hU.sites fun j hj =>
      (V j).eventually_mono (hb j hj.1).1.sites
        fun t ht => ⟨ht.1,(show t < j from ht.2).trans (show j < i from hj.2)⟩
  intro t hti
  exact U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg t hti)) fun j hj =>
    (hb j hj.1.1).1.finalSeg t hj.2

end InfinitaryCombinatorics.PCF
