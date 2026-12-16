import InfinitaryCombinatorics.Partitions.BracketPairs
import InfinitaryCombinatorics.Partitions.Classical
import InfinitaryCombinatorics.Partitions.Sierpinski

/-! Unordered pair inputs and the sharp two-colour test. A missing
colour forces monochromaticity for Bool. For countably many colours
the negative statement needs one witness hitting every colour. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v
variable {V : Type u} {K : Type v} {μ : Cardinal.{u}}

theorem pairBracket_iff_sym2 :
    PairBracket V K μ ↔ ∀ f : Sym2 V → K, ∃ s : Set V, #s = μ ∧
      ∃ k, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f s(x,y) ≠ k := by
  simp only [PairBracket,PairColoring.omits_iff]
  exact ⟨fun h f => h ((PairColoring.sym2Equiv _ _).symm f),
    fun h c => h (PairColoring.sym2Equiv _ _ c)⟩

theorem pairBracket_bool_iff : PairBracket V Bool μ ↔ PairPartition V Bool μ := by
  refine ⟨?_,fun h => h.bracket⟩
  intro h c
  obtain ⟨s,hs,k,m⟩ := h c
  refine ⟨s,!k,hs,fun x hx y hy l => ?_⟩
  have ne := PairColoring.omits_iff.mp m x hx y hy l
  cases k <;> cases e : c.color x y <;> first | rfl | exact (ne e).elim

/-- The classical lexicographic obstruction as a square-bracket witness. -/
theorem allColors_sierpinski {I : Type u} (hi : ℵ₀ ≤ #I) (e : V ↪ (I → Bool)) :
    ∃ c : PairColoring V Bool, AllColors c (Order.succ #I) :=
  not_pairBracket_iff.mp (fun h => Sierpinski.bad_coloring hi e (pairBracket_bool_iff.mp h))

/-- The countable-colour negative arrow on a specified well-ordered carrier. -/
theorem not_bracketArrow_aleph_one_iff {X : Type} [LinearOrder X] {κ : Cardinal.{0}}
    (size : #X = κ) :
    ¬ BracketArrow κ ℵ₁ ℵ₀ ↔ ∃ c : PairColoring X ℕ,
      ∀ s : Set X, ¬ s.Countable → ∀ k, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ c.color x y = k := by
  rw [bracketArrow_iff size mk_nat,not_pairBracket_iff]
  exact exists_congr fun _ => allColors_iff_uncountable

theorem Arrow.bracket {κ θ : Cardinal.{u}} (h : Arrow κ μ θ) (many : 1 < θ) :
    BracketArrow κ μ θ := by
  have : Nontrivial θ.out := one_lt_iff_nontrivial.mp (many.trans_eq (mk_out _).symm)
  exact PairPartition.bracket h

theorem bracketArrow_of_ch (ch : Cardinal.continuum.{u} = ℵ₁) :
    BracketArrow.{u} (Order.succ ℵ₁) ℵ₁ ℵ₀ := by
  have result := (Arrow.erdosRado (κ := (ℵ₀ : Cardinal.{u})) le_rfl).bracket one_lt_aleph0
  rwa [two_power_aleph0,ch,succ_aleph0] at result

end InfinitaryCombinatorics
