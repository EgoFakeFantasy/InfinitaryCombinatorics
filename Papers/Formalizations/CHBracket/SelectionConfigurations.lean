import Formalizations.CHBracket.SelectionDeletion
import Formalizations.CHBracket.SelectionUniform
import Formalizations.CHBracket.SelectionAvoidance

/-!
# The configuration lemma for a countable family of specifications

A specification is a relation to allowed nonempty sets of tails.
The lemma retains one nonempty part of one cover class. Whenever
a specification is realized there with a common value through a
used tail coordinate, it admits another realization with the same
earlier prefix and a different common value at that coordinate.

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

set_predicate Matches_d / selectionMatches_m (K P H i s x) in S :=
  ⟪∃ L, rd_entry0_sat_l(s,L,P) ∧ (∃ u, u ∈ L) ∧
    ∀ y ∈ L, y ∈ H ∧ selectionThrough_sat_l(K,i,x,y)⟫

structure Configurations (B K α W P H : S.Domain) : Prop where
  inhabited : ∃ x, S.mem x H
  tails : ∀ x, S.mem x H → S.MemberSubset x B
  duplicate : ∀ {i s x r}, S.mem s W → S.mem α i → Rd_entry_d r i K →
    S.MemberSubset x B → Matches_d (S := S) K P H i s x →
    ∃ y, Agree_d (S := S) K i x y ∧ Differ_d (S := S) K i x y ∧ Matches_d (S := S) K P H i s y

theorem matches_iff (t : ∀ y, S.mem y H ↔ Remaining_d (S := S) G K D z y) :
    Matches_d (S := S) K P₀ H i s x ↔ Realized_d (S := S) G K P₀ z s D i x := by
  constructor
  · rintro ⟨L,e,u,v⟩
    exact ⟨L,e,u,fun _ m => ⟨(t _).mp (v _ m).1,(v _ m).2⟩⟩
  rintro ⟨L,e,u,v⟩
  exact ⟨L,e,u,fun _ m => ⟨(t _).mpr (v _ m).1,(v _ m).2⟩⟩

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem configurations (small : S.CardinalLessOrEqual (pairing h.z) J w)
    (cover : ∀ y, S.MemberSubset y B → ∃ z, S.mem z J ∧ Rd_entry_d z y G)
    (valid : ∀ z y, Rd_entry_d z y G → S.MemberSubset y B)
    (sz : S.CardinalLessOrEqual (pairing h.z) W w) (P : S.Domain) :
    ∃ z H, S.mem z J ∧ (∀ y, S.mem y H → Rd_entry_d z y G) ∧
      Configurations (S := S) B K α W P H := by
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨V,b⟩ := KP.kprod_exists_l kp' J W
  have a := ZF.countable_product_l (pairing h.z) zf' h.hw small sz b
  obtain ⟨X,R,rul⟩ := h.rules G P V
  obtain ⟨D,v⟩ := saturate h.z X R
  have ex := rul.exclusions v
  obtain ⟨x,sx,u⟩ := h.avoid_all a ex
  obtain ⟨z,m,e⟩ := cover _ sx
  obtainₛ Y,t := ⟪𝒫(B)⟫
  obtainₛ H,g := ⟪y ∈ Y | selectionRemaining_sat_l(G,K,D,z,y)⟫
  have f : ∀ y, S.mem y H ↔ Remaining_d (S := S) G K D z y :=
    fun y => (g _).trans ⟨And.right,fun l => ⟨(t _).mpr (valid _ _ l.1),l⟩⟩
  refine ⟨z,H,m,fun _ q => ((f _).mp q).1,
    ⟨⟨x,(f _).mpr ⟨e,?_⟩⟩,fun _ q => (t _).mp ((g _).mp q).1,?_⟩⟩
  · intro p s i y _ d
    obtain ⟨_,_,_,w'⟩ := ex.small d
    exact fun c => u _ (coords h.z h.fn w').2 _ _ d (through_symm c)
  intro i s y r j ai usage sy c
  obtain ⟨p,l⟩ := (pairing h.z).total z s
  obtain ⟨q,c',d,y'⟩ := rul.duplicate h.z v ((b _).mpr ⟨_,m,_,j,l⟩) l sy ai usage
    ((matches_iff f).mp c)
  exact ⟨q,c',d,(matches_iff f).mpr y'⟩

theorem uniform_configurations (v : UniformTails h.z w A B K α d C J G)
    (sz : S.CardinalLessOrEqual (pairing h.z) W w) (P : S.Domain) :
    ∃ z H n s a b, S.mem z J ∧ (∀ y, S.mem y H → Rd_entry_d z y G) ∧
      Configurations (S := S) B K α W P H ∧ S.mem n w ∧ S.MemberSubset s n ∧
      S.MemberSubset s A ∧ S.mem a d ∧ S.mem b d ∧ CommonSplits h.z w A K α C G z n s a b := by
  obtain ⟨z,H,j,t,r⟩ := h.configurations v.small v.cover (fun _ _ e => (v.valid e).2) sz P
  obtain ⟨n,s,a,b,u⟩ := v.split _ j
  exact ⟨z,H,n,s,a,b,j,t,r,u⟩

end Coordinates
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
