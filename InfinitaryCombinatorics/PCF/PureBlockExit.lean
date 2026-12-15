import InfinitaryCombinatorics.PCF.ForwardClub

/-!
# Simultaneous exclusion of a recipient ω-block

On almost every source site the high entries cannot lie in a
generator indexed by a high pure label from the chosen ω-block
below or at the terminal cap. This is a fibrewise statement;
there is no uniform threshold in the original law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {k : I → Cardinal.{u}}
  {U : Ideal I} {τ χ : Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}

theorem HeightTrap.pure_block_exit
    (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hs : χ.IsSingular) (hp : pseudopower χ = Order.succ χ)
    (hr : τ.IsRegular) (hne : Order.succ χ ≠ τ) :
    U.Eventually fun j => ∃ d : ℕ, ∀ n ≥ d, ∀ t,
      finStep (k t) (n+1) ≤ τ → (j,n+1) ∈ B (finStep (k t) (n+1)) →
      omegaStep (k t) ≠ χ := by
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨ξ,hξ,he⟩ := (h.generates.generates _).tail_of_minimal_pp hs h.regular h.prog hp
    obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
    apply U.eventually_mono (h.avoid _ hlt)
    rintro j ⟨d,hd⟩
    refine ⟨max m d,fun n hn t _ hmem hχ => ?_⟩
    have hhigh : (t,n+1) ∈ B (Order.succ χ) := he (t,n+1)
      (hm n ((le_max_left _ _).trans hn) _ (hξ.trans_eq hχ.symm))
      ((finStep_lt_omegaStep _ _).trans_eq hχ)
    exact hd n ((le_max_right _ _).trans hn) (h.generates.transitive _ _ hhigh hmem)
  have ht' : τ < χ := lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun h' =>
    hs.not_isRegular (h' ▸ hr)
  obtain ⟨m,hm⟩ := uniform_finStep_cross τ
  exact U.eventually_mono h.enter fun _ _ =>
    ⟨m,fun n hn t hτ _ hχ => hτ.not_gt (hm n hn _ (ht'.trans_eq hχ.symm))⟩

end InfinitaryCombinatorics.PCF
