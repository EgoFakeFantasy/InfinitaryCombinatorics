import Formalizations.CHBracket.TestingProgram

/-!
# A sequence of distinct tests from a given infinite set

Assign a different member of the set to each original slot.
Use the recurrent tasks to realize these assignments in order.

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

structure Sequence (w R U F : S.Domain) : Prop where
  seq : Spaced (S := S) w F
  task : ∀ {n t}, Rd_entry_d n t F → ∃ c, S.mem c U ∧ Task_d (S := S) R t n c
  unique : ∀ {n m t r c}, Rd_entry_d n t F → Rd_entry_d m r F →
    Task_d (S := S) R t n c → Task_d (S := S) R r m c → n = m

namespace Program
variable (v₀ : Program (S := S) w k α K E D R)
include v₀

theorem sequence (sub : S.MemberSubset U E) (inf : ¬ Finite_d (pairing v₀.z) w U) :
    ∃ F, Sequence (S := S) w R U F := by
  have zf' := ZFC.models_zf_l v₀.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨J,inj⟩ := omega_into v₀.z v₀.hw inf
  obtain ⟨X,p⟩ := KP.kprod_exists_l kp' w w
  obtainₛ L,l' := ⟪z ∈ X | ∃ n t, kpair0_sat_l(z,n,t) ∧
    ∃ c, rd_entry0_sat_l(n,c,J) ∧ testingTask_sat_l(R,t,n,c)⟫
  have q : Table w w L (fun n t => ∃ c, Rd_entry_d n c J ∧ Task_d (S := S) R t n c) :=
    cut_table kp' p l'
  obtain ⟨F,f,h⟩ := spacing v₀.z v₀.hw (R := L) (by
    intro n hn l hl
    obtain ⟨c,hc,e⟩ := inj.1.2.2 _ hn
    obtain ⟨t,ht,u,g⟩ := v₀.jobs.runs hn (sub _ hc) hl
    exact ⟨t,ht,u,(q.2 _ _).mpr ⟨hn,ht,c,e,g⟩⟩)
  have job {n t} (e : Rd_entry_d n t F) := ((q.2 _ _).mp (h _ _ e)).2.2
  refine ⟨F,f,?_,?_⟩
  · intro n t e
    obtain ⟨c,a,g⟩ := job e
    exact ⟨c,inj.1.output_mem_of_pairMember a,g⟩
  intro n m t r c e e' a b
  obtain ⟨_,g,d⟩ := job e
  obtain ⟨_,g',d'⟩ := job e'
  obtain rfl := (v₀.jobs.unique a d).2
  obtain rfl := (v₀.jobs.unique b d').2
  exact inj.2 _ _ _ g g'

end Program

namespace Sequence
variable (v₀ : Sequence (S := S) w R U F)
include v₀

theorem axis (p₀ : Program (S := S) w k α K E D R) (e : Rd_entry_d n t F)
    (d : Rd_entry_d t i D) : Rd_entry_d n i K := by
  obtain ⟨c,_,g⟩ := v₀.task e
  obtain ⟨j,_,h⟩ := p₀.host.2.1 _ (p₀.jobs.valid g).2.1
  obtain rfl := fixed p₀.z p₀.input.fn d (p₀.data g h)
  exact h

theorem data (p₀ : Program (S := S) w k α K E D R) (e : Rd_entry_d n t F)
    (d : Rd_entry_d n i K) : Rd_entry_d t i D := by
  obtain ⟨_,_,g⟩ := v₀.task e
  exact p₀.data g d

end Sequence

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
