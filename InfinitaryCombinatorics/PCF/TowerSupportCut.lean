import InfinitaryCombinatorics.PCF.RepeatedCutDichotomy

/-!
# Principal or limit, at the very same cofinality law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
/-- Here the support can be arbitrary and the law is fixed in advance.
No continuity of the regular labels is required. -/
theorem RecurrentPrefixTower.law_cut (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hS : S ⊆ T) (hu : U.IsUltrafilterDual) (hs : U.Eventually S)
    (ht : HasTrueCofinality (frame b U) (length τ)) (hl : τ < μ) :
    (∃ i ∈ S, U = Ideal.excludePoint i ∧ b i = τ) ∨
      ∃ i ∈ StrictLimitPoints S, CutLaw S i U := by
  have hr (i) := (h.table.progressive hk hp i).1
  let F := {i | U.Eventually (Iic i : Set (Point δ))}
  obtain ⟨j,hj⟩ := he τ hl
  have hj' : j ∈ F := by
    apply (hu.eventually_or_eventually_not (Iic j : Set (Point δ))).resolve_right
    intro hn
    have hx : OnSupport b (S ∩ (Iic j)ᶜ) τ :=
      ⟨U,hu,fun hh => (hu.small_iff_not_eventually _).mp hh (U.eventually_and hs hn),ht⟩
    obtain ⟨l,hl',hb⟩ := hx.lower hr
    exact hj.not_ge ((hg (lt_of_not_ge (show ¬l ≤ j from hl'.2)).le).trans ((h.over l (hS hl'.1)).le.trans hb))
  obtain ⟨i,hi,hm⟩ := wellFounded_lt.has_min F ⟨j,hj'⟩
  by_cases hx : U = Ideal.excludePoint i
  · subst U
    exact Or.inl ⟨i,(Ideal.excludePoint_eventually_iff i _).mp hs,rfl,
      unique_tcf _ (principal_tcf b hr i) ht⟩
  have hh : U.Eventually (fun l => l ≠ i) := by
    exact (hu.eventually_or_eventually_not (fun l => l = i)).resolve_left
      fun heq => hx ((hu.pushforward_eq_excludePoint_iff_eventually_eq id i).mpr heq)
  have hc : CutLaw S i U := by
    refine ⟨hu, U.eventually_mono (U.eventually_and hs (U.eventually_and hi hh))
      (fun _ p => ⟨p.1,lt_of_le_of_ne p.2.1 p.2.2⟩),?_⟩
    intro l hl'
    apply (hu.eventually_or_eventually_not (fun t => l < t)).resolve_right
    exact fun hn => hm l (U.eventually_mono hn fun _ p => le_of_not_gt p) hl'
  exact Or.inr ⟨i,hc.strict_limit,hc⟩

end InfinitaryCombinatorics.PCF
