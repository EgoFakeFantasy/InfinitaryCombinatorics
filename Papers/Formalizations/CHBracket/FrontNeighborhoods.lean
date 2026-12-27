import Formalizations.CHBracket.FrontDecision

/-!
# One neighborhood for a finite expansion

An address is used only through its nonemptiness and the ability to
refine two of its labels while retaining their terminal tests.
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
open Reading
namespace TailSystem
variable (τ : TailSystem π)

abbrev Test (X K Z F G r U p) :=
  Terminal_d (S := S) X K τ.Q π.R Z F G r U p

def DirectedTests (X K Z F G Y U : S.Domain) :=
  (∃ r, S.mem r Y) ∧ ∀ r, S.mem r Y → ∀ s, S.mem s Y →
    ∃ t, S.mem t Y ∧ ∀ p, S.mem p τ.Q →
      τ.Test X K Z F G r U p ∨ τ.Test X K Z F G s U p → τ.Test X K Z F G t U p

set_predicate Local_d / frontLocal_m (X K Q R Z F G Y U D A) in S :=
  ⟪A ⊆ D → ∃ r ∈ Y, ∀ p ∈ Q, ∀ C, rd_entry0_sat_l(p,C,A) →
    Formula.satisfies_isEmpty_iff(C) → frontTerminal_sat_l(X,K,Q,R,Z,F,G,r,U,p)⟫

theorem neighborhood (hw : S.IsOmega w) (f : Finite_d (pairing π.z) w D)
    (h : τ.DirectedTests X K Z₀ F G Y U)
    (localize : ∀ p, S.mem p τ.Q → ∀ C, Rd_entry_d p C D → (∀ x, ¬ S.mem x C) →
      ∃ r, S.mem r Y ∧ τ.Test X K Z₀ F G r U p) :
    ∃ r, S.mem r Y ∧ ∀ p, S.mem p τ.Q → ∀ C, Rd_entry_d p C D → (∀ x, ¬ S.mem x C) →
      τ.Test X K Z₀ F G r U p := by
  let Q := τ.Q
  let R := π.R
  let ρ := ((((((((((Definable.nilEnv X).push X).push K).push Q).push R).push Z₀).push F).push G).push Y).push U).push D
  let φ : UnarySchema 10 := {
    code := closedₛ frontLocal_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read A : φ.denote ρ A ↔ Local_d (S := S) X K Q R Z₀ F G Y U D A :=
    readₛ frontLocal_sat_l π.z.1 (ρ.push A) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices t : φ.denote ρ D from (read D).mp t (fun _ m => m)
  refine ZF.finite_ind_l (pairing π.z) (ZFC.models_zf_l π.z) hw φ ρ ?_ ?_ D f
  · intro O e
    obtain ⟨r,v⟩ := h.1
    exact (read O).mpr (fun _ => ⟨r,v,fun _ _ _ ⟨_,_,m⟩ => (e _ m).elim⟩)
  intro A z B _ ih add
  apply (read B).mpr
  intro sub
  obtain ⟨r,v,l⟩ := (read _).mp ih (fun _ m => sub _ ((add _).mpr (.inl m)))
  have zd := sub _ ((add _).mpr (.inr rfl))
  have one : ∃ s, S.mem s Y ∧ ∀ p, S.mem p τ.Q → ∀ C, KPair_d S z p C →
      (∀ x, ¬ S.mem x C) → τ.Test X K Z₀ F G s U p := by
    by_cases b : ∃ p, S.mem p τ.Q ∧ ∃ C, KPair_d S z p C ∧ ∀ x, ¬ S.mem x C
    · obtain ⟨p,hp,C,c,e⟩ := b
      obtain ⟨s,w',d⟩ := localize _ hp _ ⟨_,c,zd⟩ e
      refine ⟨s,w',?_⟩
      intro q _ _ o _
      obtain ⟨rfl,_⟩ := kpair_injective_l _ c o
      exact d
    exact ⟨r,v,fun _ m _ c e => (b ⟨_,m,_,c,e⟩).elim⟩
  obtain ⟨s,m,d⟩ := one
  obtain ⟨t,k',u⟩ := h.2 _ v _ m
  refine ⟨t,k',?_⟩
  rintro p hp C ⟨y,c,b⟩ e
  apply u _ hp
  rcases (add _).mp b with g|rfl
  · exact .inl (l _ hp _ ⟨_,c,g⟩ e)
  exact .inr (d _ hp _ c e)

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
