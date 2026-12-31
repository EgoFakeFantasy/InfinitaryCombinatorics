import Formalizations.CHBracket.TestingJobs
import Formalizations.CHBracket.SelectionStages

/-!
# The test schedule is supported by the reading tree

At a task use the requested original coordinate. Assign all other
slots to the first axis. In particular, each task has a flag on
the first axis immediately before it.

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

set_predicate Axis_d / testingAxis_m (α K R t i) in S :=
  ⟪(∃ n c, testingTask_sat_l(R,t,n,c) ∧ rd_entry0_sat_l(n,i,K)) ∨
    ((¬ ∃ n c, testingTask_sat_l(R,t,n,c)) ∧ Formula.satisfies_extensionalEq_iff_eq(i,α))⟫

structure Program (w k α K E D R : S.Domain) : Prop where
  z : S.Models ZFC
  hw : S.IsOmega w
  host : Fn0_d w k K
  jobs : Jobs (S := S) w E R
  input : Input (S := S) w k D K
  axis : ∀ {t i}, S.mem t w → (Rd_entry_d t i D ↔ Axis_d (S := S) α K R t i)

theorem program (Z : S.Models ZFC) (hw : S.IsOmega w) (f : Fn0_d w k K)
    (first : Returns_d (S := S) w K α)
    (small : S.CardinalLessOrEqual (pairing Z) E w) (ne : ∃ c, S.mem c E) :
    ∃ D R, Program (S := S) w k α K E D R := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨r,_,_,e⟩ := first _ ho
  obtain ⟨R,v⟩ := jobs Z hw small ne
  obtain ⟨X,p⟩ := KP.kprod_exists_l kp' w k
  obtainₛ D,d := ⟪z ∈ X | ∃ t i, kpair0_sat_l(z,t,i) ∧ testingAxis_sat_l(α,K,R,t,i)⟫
  have q : Table w k D (Axis_d (S := S) α K R) := cut_table kp' p d
  have used {t i} (g : Axis_d (S := S) α K R t i) : ∃ n, Rd_entry_d n i K := by
    rcases g with ⟨n,_,_,b⟩|⟨_,rfl⟩
    · exact ⟨_,b⟩
    exact ⟨r,e⟩
  refine ⟨D,R,Z,hw,f,v,⟨q.graph ?_ ?_,fun h => used ((q.2 _ _).mp h).2.2⟩,?_⟩
  · intro t _
    by_cases h : ∃ n c, Task_d (S := S) R t n c
    · obtain ⟨n,c,a⟩ := h
      obtain ⟨i,hi,l'⟩ := f.2.1 _ (v.valid a).2.1
      exact ⟨i,hi,.inl ⟨n,c,a,l'⟩⟩
    exact ⟨α,(coords Z f e).2,.inr ⟨h,rfl⟩⟩
  · rintro _ _ _ _ _ _ (⟨_,_,a,b⟩|⟨u,rfl⟩) (⟨_,_,a',b'⟩|⟨u',rfl⟩)
    · obtain ⟨rfl,_⟩ := v.unique a a'
      exact fixed Z f b b'
    · exact (u' ⟨_,_,a⟩).elim
    · exact (u ⟨_,_,a'⟩).elim
    rfl
  intro t i ht
  refine (q.2 _ _).trans ⟨fun g => g.2.2,?_⟩
  intro g
  obtain ⟨_,l'⟩ := used g
  exact ⟨ht,(coords Z f l').2,g⟩

namespace Program
variable (v₀ : Program (S := S) w k α K E D R)
include v₀

theorem data (u : Task_d (S := S) R t n c) (e : Rd_entry_d n i K) :
    Rd_entry_d t i D := (v₀.axis (v₀.jobs.valid u).1).mpr (.inl ⟨_,_,u,e⟩)

theorem tail_job (e : Rd_entry_d t i D) (ne : i ≠ α) : ∃ n c, Task_d (S := S) R t n c := by
  rcases (v₀.axis (coords v₀.z v₀.input.fn e).1).mp e with ⟨n,c,a,_⟩|⟨_,h⟩
  · exact ⟨_,_,a⟩
  exact (ne h).elim

theorem flag (u : Task_d (S := S) R t n c) (sc : S.SuccessorOf t r) :
    Rd_entry_d r α D := by
  have ow := v₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l v₀.z))
  refine (v₀.axis (ow.transitive _ (v₀.jobs.valid u).1 _ sc.predecessor_mem)).mpr (.inr ⟨?_,rfl⟩)
  rintro ⟨_,_,j⟩
  exact v₀.jobs.gap j u sc

end Program

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
