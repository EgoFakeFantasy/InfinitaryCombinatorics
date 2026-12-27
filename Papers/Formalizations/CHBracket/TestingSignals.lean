import Formalizations.CHBracket.TestingPruning

/-!
# Finite test signals in the encoded word

An enabled task on a tail axis contributes its test with the sign
of the data bit. A word is legal when no tail one is unmarked and
no test has both signs.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

set_predicate Mark_d / testingMark_m (α D R l y t c) in S :=
  ⟪t ∈ l ∧ ¬ rd_entry0_sat_l(t,α,D) ∧ (∃ n, testingTask_sat_l(R,t,n,c)) ∧
    ∃ r ∈ y, Formula.satisfies_isSuccessor_iff(t,r)⟫

set_predicate Plus_d / testingPlus_m (α D R l y c) in S :=
  ⟪∃ t, Mark_d(α,D,R,l,y,t,c) ∧ t ∈ y⟫

set_predicate Minus_d / testingMinus_m (α D R l y c) in S :=
  ⟪∃ t, Mark_d(α,D,R,l,y,t,c) ∧ ¬ t ∈ y⟫

set_predicate Legal_d / testingLegal_m (α D R l y) in S :=
  ⟪(∀ t ∈ y, ¬ rd_entry0_sat_l(t,α,D) → ∃ c, Mark_d(α,D,R,l,y,t,c)) ∧
    ∀ c, Plus_d(α,D,R,l,y,c) → ¬ Minus_d(α,D,R,l,y,c)⟫

set_predicate Uses_d / testingUses_m (α D R l y U) in S :=
  ⟪∀ t c, Mark_d(α,D,R,l,y,t,c) → c ∈ U⟫

theorem raised_first (p₀ : Program (S := S) w k α K E D R)
    (v₀ : Sequence (S := S) w R U F) (h : Raised_d (S := S) F r) : Rd_entry_d r α D := by
  obtain ⟨_,_,e,sc⟩ := h
  obtain ⟨_,_,g⟩ := v₀.task e
  exact p₀.flag g sc

namespace Sequence
variable (v₀ : Sequence (S := S) w R U F)
include v₀

theorem marked (p₀ : Program (S := S) w k α K E D R)
    (p : Stamp_d (S := S) F n x l y) (h : Mark_d (S := S) α D R l y t c) :
    S.mem c U ∧ ∃ j, Rd_entry_d j t F ∧ Task_d (S := S) R t j c := by
  obtain ⟨_,_,⟨m,b⟩,r,hr,sc⟩ := h
  rcases ((p.2.2 _).mp hr).2 with ⟨j,s,g,d⟩|⟨j,_,g⟩
  · obtain rfl := p₀.z.1.eq_of_same_members t s (fun _ => (sc _).trans (d _).symm)
    obtain ⟨c',mc,a⟩ := v₀.task g
    obtain ⟨rfl,rfl⟩ := p₀.jobs.unique b a
    exact ⟨mc,_,g,b⟩
  obtain ⟨_,_,a⟩ := v₀.task g
  exact (p₀.jobs.gap a b sc).elim

theorem legal (p₀ : Program (S := S) w k α K E D R)
    (p : Stamp_d (S := S) F n x l y) :
    Legal_d (S := S) α D R l y ∧ Uses_d (S := S) α D R l y U := by
  have ow := p₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l p₀.z))
  refine ⟨⟨?_,?_⟩,fun _ _ h => (v₀.marked p₀ p h).1⟩
  · intro t m ne
    obtain ⟨tl,d⟩ := (p.2.2 _).mp m
    rcases d with h|⟨j,_,e⟩
    · exact (ne (raised_first p₀ v₀ h)).elim
    obtain ⟨c,_,a⟩ := v₀.task e
    obtain ⟨r,_,sc⟩ := p₀.jobs.prev a
    have rl := (ow.mem (coords p₀.z v₀.seq.fn p.1).2).transitive _ tl _ sc.predecessor_mem
    exact ⟨c,tl,ne,⟨_,a⟩,r,(p.2.2 _).mpr ⟨rl,.inl ⟨_,_,e,sc⟩⟩,sc⟩
  rintro c ⟨_,h,hit⟩ ⟨_,h',miss⟩
  obtain ⟨_,_,e,g⟩ := v₀.marked p₀ p h
  obtain ⟨_,_,e',g'⟩ := v₀.marked p₀ p h'
  obtain rfl := v₀.unique e e' g g'
  obtain rfl := fixed p₀.z v₀.seq.fn e e'
  exact miss hit

end Sequence

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
