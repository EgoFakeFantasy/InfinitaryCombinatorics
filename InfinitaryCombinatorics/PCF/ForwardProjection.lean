import InfinitaryCombinatorics.PCF.TerminalProjection

/-!
# The first cut of a prescribed law, without changing it

Use the least bounded prefix carrying the ultrafilter itself.
Taking the earliest cut in the spectrum would allow a different
ultrafilter and would not give this conclusion.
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

theorem terminal_fixed_cut (hu : U.IsUltrafilterDual)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (ht : TerminalDefect k μ U τ) (hlo : U.Eventually fun t => horizontalRow k 0 t < τ) :
    ∃ l, CutLaw univ l U := by
  let S := {l : Point δ | U.Eventually (Iic l : Set (Point δ))}
  obtain ⟨t,ht'⟩ := he τ ht.below
  have hm : t ∈ S := by
    apply U.eventually_mono hlo
    intro j hj
    exact le_of_not_gt fun hgt =>
      (ht'.trans ((hg hgt).trans (base_lt_horizontalRow _ 0 _))).not_ge hj.le
  obtain ⟨x,hx,hmin⟩ := wellFounded_lt.has_min S ⟨t,hm⟩
  change U.Eventually (Iic x : Set (Point δ)) at hx
  have hne : U.Eventually fun j => j ≠ x := by
    apply (hu.eventually_or_eventually_not (fun j => j = x)).resolve_left
    intro heq
    have hU := (hu.pushforward_eq_excludePoint_iff_eventually_eq (fun j => j) x).mpr heq
    rw [Ideal.pushforward_id] at hU
    have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
    have hv := ht.value
    rw [hU] at hv
    exact ht.missing ⟨x,unique_tcf _ (principal_tcf _ hr x) hv⟩
  refine ⟨x,hu,U.eventually_mono (U.eventually_and hx hne)
    (fun _ hj => ⟨trivial,lt_of_le_of_ne hj.1 hj.2⟩),?_⟩
  intro j hj
  apply (hu.eventually_or_eventually_not (fun t => j < t)).resolve_right
  intro hn
  exact hmin j (show j ∈ S from U.eventually_mono hn fun _ h => le_of_not_gt h) hj

theorem CutLaw.strict_above (h : CutLaw C l U)
    (hg : StrictMono k) (he : U.Eventually fun t => ν < k t) : ν < k l := by
  by_contra hn
  exact h.ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and h.sites he) fun t ht =>
      hn (ht.2.trans (hg ht.1.2)))

end InfinitaryCombinatorics.PCF
