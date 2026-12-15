import InfinitaryCombinatorics.MAD.LaflammeSelection
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Universal rows and the game on an almost disjoint family

Laflamme, arXiv:math/9501209, Definition 1.2(6) and Theorem 2.16,
and Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Corollary 13.
-/

namespace InfinitaryCombinatorics
open Set
namespace SetIdeal.Laflamme
variable {J : SetIdeal ℕ}

/-- ω-diagonalizability of the dual filter by dual-universal sets:
in some row, all but finitely many blocks meet the given dual member.
The exceptional family consists of blocks, not points. -/
def Diagonal (J : SetIdeal ℕ) : Prop :=
  ∃ F : ℕ → Set (Set ℕ), (∀ n, FinPositive J (F n)) ∧
    ∀ u : Set ℕ, J.Small (· ∉ u) → ∃ n, {s ∈ F n | Disjoint s u}.Finite

theorem diagonal_iff_not_ss :
    Diagonal J ↔ ¬ ShelahSteprans J := by
  constructor
  · rintro ⟨F,hF,h⟩ hs
    obtain ⟨b,hb,hi⟩ := hs.simultaneous F hF
    obtain ⟨n,hn⟩ := h bᶜ (J.subset_small hb (fun _ hy =>
      Classical.byContradiction fun hn => hy hn))
    exact hi n (hn.subset fun s h' =>
      ⟨h'.1,Set.disjoint_left.mpr fun _ hx hxc => hxc (h'.2 hx)⟩)
  · intro hn
    unfold ShelahSteprans at hn
    push Not at hn
    obtain ⟨X,hX,h⟩ := hn
    exact ⟨fun _ => X,fun _ => hX,fun u hu => ⟨0,(h uᶜ hu).subset fun s hs =>
      ⟨hs.1,fun _ hx => Set.disjoint_left.mp hs.2 hx⟩⟩⟩

theorem second_iff_diagonal (hj : Admissible J) :
    SecondWins J ↔ Diagonal J :=
  (second_iff_not_ss hj).trans diagonal_iff_not_ss.symm

end SetIdeal.Laflamme
namespace MADTheory
open SetIdeal.Laflamme
variable {A : Set (Set ℕ)}

/-- Even without maximality, I cannot win on an infinite AD family. -/
theorem no_first_win (ha : R0.AlmostDisjoint A) :
    ¬ FirstWins (generatedIdeal A) :=
  not_first_of_weakP (generated_admissible ha) (generated_weakP ha)

/-- On the actual AD ideal, undeterminacy is *equivalent* to SS. -/
theorem game_undetermined_iff_ss (ha : R0.AlmostDisjoint A) :
    ¬ Determined (generatedIdeal A) ↔ SS A := by
  rw [Determined,not_or,second_iff_not_ss (generated_admissible ha),not_not,
    ss_iff_generated]
  exact ⟨And.right, fun h => ⟨no_first_win ha,h⟩⟩

theorem ss_iff_no_separator (ha : R0.AlmostDisjoint A) :
    SS A ↔ ¬ Separated (generatedIdeal A) := by
  rw [separated_iff_not_ss (generated_admissible ha),not_not,ss_iff_generated]

/-- Actual generated ideals of SS families cannot be countable unions
of closed sets, without invoking any determinacy result. -/
theorem no_closed_union_of_ss (h : SS A) (ha : R0.AlmostDisjoint A)
    (C : ℕ → Set (ℕ → Bool)) (hc : ∀ n, IsClosed (C n)) :
    SetIdeal.codes (generatedIdeal A) ≠ ⋃ n, C n := by
  intro he
  apply (ss_iff_no_separator ha).mp h
  refine ⟨C,hc,he.subset,fun x hx hs => ?_⟩
  have hx' : (generatedIdeal A).Small (· ∈ {i | x i = true}) := he.symm.subset hx
  apply (generated_admissible ha).1
  exact (generatedIdeal A).subset_small ((generatedIdeal A).union_small hx' hs)
    (fun i _ => em (x i = true))

end MADTheory
end InfinitaryCombinatorics
