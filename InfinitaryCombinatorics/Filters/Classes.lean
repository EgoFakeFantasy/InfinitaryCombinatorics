import InfinitaryCombinatorics.Filters.Basic
import InfinitaryCombinatorics.Foundations.AlmostContainment

/-! Tallness, Fréchet ideals and P-ideals on arbitrary carriers. Almost
inclusion modulo an ideal specializes to finite-error containment. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set
universe u
variable {X : Type u}

def Tall (J : SetIdeal X) : Prop :=
  ∀ s : Set X, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ J.Small (· ∈ t)

def Frechet (J : SetIdeal X) : Prop :=
  ∀ s, Positive J s → ∃ t ⊆ s, t.Infinite ∧ ∀ a : Set X, J.Small (· ∈ a) → (t ∩ a).Finite

def AlmostIncluded (J : SetIdeal X) (a b : Set X) : Prop := J.Small (· ∈ a \ b)

theorem AlmostIncluded.trans {J : SetIdeal X} {a b c : Set X}
    (hab : AlmostIncluded J a b) (hbc : AlmostIncluded J b c) : AlmostIncluded J a c := by
  apply J.subset_small (J.union_small hab hbc)
  intro x hx
  by_cases hb : x ∈ b
  · exact Or.inr ⟨hb, hx.2⟩
  · exact Or.inl ⟨hx.1, hb⟩

theorem finite_almostIncluded (a b : Set X) :
    AlmostIncluded (PcfProject.Ideal.finiteSet X) a b ↔ AlmostSubset a b := Iff.rfl

def PIdeal (J : SetIdeal X) :=
  ∀ s : ℕ → Set X, (∀ i, J.Small (· ∈ s i)) → ∃ a : Set X, J.Small (· ∈ a) ∧ ∀ i, AlmostSubset (s i) a

def PFilter (F : Filter X) :=
  ∀ s : ℕ → Set X, (∀ i, s i ∈ F) → ∃ a ∈ F, ∀ i, AlmostSubset a (s i)

theorem pIdeal_iff (J : SetIdeal X) : PIdeal J ↔ PFilter (dual J) := by
  constructor
  · intro h s hs
    obtain ⟨a,ha,he⟩ := h (fun i => (s i)ᶜ) (fun i => hs i)
    refine ⟨aᶜ,by rwa [mem_dual,compl_compl],fun i => ?_⟩
    exact (he i).subset fun _ hx => ⟨hx.2,hx.1⟩
  · intro h s hs
    obtain ⟨a,ha,he⟩ := h (fun i => (s i)ᶜ) (fun i => by
      rw [mem_dual,compl_compl]; exact hs i)
    refine ⟨aᶜ,ha,fun i => ?_⟩
    exact (he i).subset fun _ hx => ⟨not_not.mp hx.2,fun h => h hx.1⟩

end InfinitaryCombinatorics.SetIdeal
