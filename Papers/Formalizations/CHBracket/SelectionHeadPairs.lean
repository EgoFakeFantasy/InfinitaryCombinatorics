import Formalizations.CHBracket.SelectionRepresentatives
import Formalizations.CHBracket.SelectionChoices

/-!
# One common split per first address

Apply the color property to the entire finite range of the tail
graph. The selected ordered pair depends only on the current first
address.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate HeadPair_d / selectionHeadPair_m (N K α l C Y a b t z) in S :=
  ⟪∃ u ∈ N, ∃ v ∈ N, kpair0_sat_l(z,u,v) ∧ selectionNear_sat_l(l,t,u) ∧
    selectionNear_sat_l(l,t,v) ∧ arrayBefore_sat_l(K,α,u,v) ∧
    ∀ y ∈ Y, selectionBoth_sat_l(C,u,v,y,a,b)⟫

structure HeadChoices (N K α l C a b F G R : S.Domain) : Prop where
  get : ∀ {x t}, Rd_entry_d x t F →
    ∃ z u v, Rd_entry_d t z R ∧ KPair_d S z u v ∧ S.mem u N ∧ S.mem v N ∧
      Near_d (S := S) l t u ∧ Near_d (S := S) l t v ∧ Before_d (S := S) K α u v ∧
      ∀ x y, Rd_entry_d x y G → Both_d (S := S) C u v y a b
  unique : ∀ {u z z'}, Rd_entry_d u z R → Rd_entry_d u z' R → z = z'

theorem choose_heads (Z : S.Models ZFC) (pw : S.IsPowerSetOf N A)
    (r : RichSplits Z w k α D K A B C H n₀ s a b)
    (hn : S.mem n w) (hl : S.mem l w) (sm : S.MemberSubset n₀ l)
    (f : Labels_d (S := S) k D K α N H n₀ s n X F G) :
    ∃ R, HeadChoices (S := S) N K α l C a b F G R := by
  obtain ⟨Y,fin,sub,hit⟩ := history_range Z r.co.hw hn f.1 f.2.2.1
  obtain ⟨U,_,us,first_hit⟩ := history_range Z r.co.hw hn f.1 f.2.1.1
  have zf' := ZFC.models_zf_l Z
  obtainₛ V,g := ⟪t ∈ U | historyTrunc_sat_l(n₀,t,s)⟫
  let ρ := ((((((((Definable.nilEnv N).push N).push K).push α).push l).push C).push Y).push a).push b
  let φ : BinarySchema 8 := {
    code := closedₛ selectionHeadPair_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read t z : φ.denote ρ t z ↔ HeadPair_d (S := S) N K α l C Y a b t z :=
    readₛ selectionHeadPair_sat_l Z.1 ((ρ.push t).push z) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have total : ∀ t, S.mem t V → ∃ z, HeadPair_d (S := S) N K α l C Y a b t z := by
    intro t ht
    obtain ⟨ht',p⟩ := (g _).mp ht
    obtain ⟨t',j⟩ := truncate Z l t
    have subA : S.MemberSubset t' A :=
      fun _ h => (pw _).mp (us _ ht') _ ((j _).mp h).1
    obtain ⟨u,v,d,e,h,i,o,c⟩ := r.split hl (trunc_sub j) subA sm (trunc_between sm j p) fin sub
    obtain ⟨z,m⟩ := (pairing Z).total u v
    exact ⟨z,u,(pw _).mpr d,v,(pw _).mpr e,m,near_trans (near_of j) (near_symm (near_of i)),
      near_trans (near_of j) (near_symm (near_of o)),h,c⟩
  obtain ⟨L,R,fn,k'⟩ := select_graph Z φ ρ read total
  refine ⟨R,?_,fun e g' => fixed Z fn e g'⟩
  intro x t e
  have tV : S.mem t V := (g _).mpr ⟨first_hit _ _ e,f.2.1.2.1 _ _ e⟩
  obtain ⟨z,_,j⟩ := fn.2.1 _ tV
  obtain ⟨u,m,v,d,p,h,l',b',c⟩ := k' _ _ j
  exact ⟨z,u,v,j,p,m,d,h,l',b',fun _ _ u' => c _ (hit _ _ u')⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
