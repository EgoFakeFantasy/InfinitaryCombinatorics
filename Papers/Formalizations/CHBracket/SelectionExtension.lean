import Formalizations.CHBracket.SelectionBasis

/-!
# The local decision property of a maximal dense filter base

A set which cannot be added is missed by one member of the base
on a whole cone. Localizing this statement allows us to shrink
the cone while retaining the same filter base.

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

set_predicate Enlarged_d / selectionEnlarged_m (F A B) in S :=
  ⟪∃ C ∈ F, ∀ x ∈ C, x ∈ A → x ∈ B⟫

set_predicate Subcone_d / selectionSubcone_m (X R o c) in S :=
  ⟪∀ x ∈ X, rd_entry0_sat_l(c,x,R) → rd_entry0_sat_l(o,x,R)⟫

structure Cones (X O R : S.Domain) : Prop where
  base : ∃ o, S.mem o O
  dense : Dense_d (S := S) O R X
  common : ∀ {o c x}, S.mem o O → S.mem c O → S.mem x X → Rd_entry_d o x R → Rd_entry_d c x R →
    ∃ b, S.mem b O ∧ Subcone_d (S := S) X R o b ∧ Subcone_d (S := S) X R c b

namespace Maximal
variable (h : Maximal (S := S) X O R F)
include h

theorem sub (a : S.mem A F) : S.MemberSubset A X := (h.basis.2.1 _ a).1

theorem hit (a : S.mem A F) (b : S.mem o O) : ∃ x, S.mem x A ∧ Rd_entry_d o x R :=
  (h.basis.2.1 _ a).2 _ b

theorem both (a : S.mem A F) (b : S.mem B F) :
    ∃ C, S.mem C F ∧ S.MemberSubset C A ∧ S.MemberSubset C B := h.basis.2.2 _ a _ b

theorem add (Z : S.Models ZFC) (ax : S.MemberSubset A X)
    (u : ∀ C, S.mem C F → ∀ o, S.mem o O → ∃ x, S.mem x C ∧ Rd_entry_d o x R ∧ S.mem x A) :
    S.mem A F := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ W,w' := ⟪𝒫(X)⟫
  obtainₛ G,t := ⟪B ∈ W | selectionEnlarged_sat_l(F,A,B)⟫
  have s : S.MemberSubset F G := fun B b =>
    (t _).mpr ⟨(w' _).mpr (h.sub b),B,b,fun _ m _ => m⟩
  refine h.full G ⟨s _ h.basis.1,?_,?_⟩ s A
    ((t _).mpr ⟨(w' _).mpr ax,X,h.basis.1,fun _ _ m => m⟩)
  · intro B b
    obtain ⟨m,C,c,r⟩ := (t _).mp b
    refine ⟨(w' _).mp m,?_⟩
    intro o e
    obtain ⟨x,d,l,z⟩ := u _ c _ e
    exact ⟨x,r _ d z,l⟩
  intro B b D d
  obtain ⟨_,C,c,r⟩ := (t _).mp b
  obtain ⟨_,E,e,q⟩ := (t _).mp d
  obtain ⟨Y,g,i,j⟩ := h.both c e
  obtainₛ V,v := ⟪x ∈ Y | x ∈ A⟫
  exact ⟨V,(t _).mpr ⟨(w' _).mpr (fun _ a => ax _ ((v _).mp a).2),
    Y,g,fun _ y a => (v _).mpr ⟨y,a⟩⟩,
    fun _ a => r _ (i _ ((v _).mp a).1) ((v _).mp a).2,
    fun _ a => q _ (j _ ((v _).mp a).1) ((v _).mp a).2⟩

theorem miss (Z : S.Models ZFC) (ax : S.MemberSubset A X) (u : ¬ S.mem A F) :
    ∃ C, S.mem C F ∧ ∃ o, S.mem o O ∧ ∀ x, S.mem x C → Rd_entry_d o x R → ¬ S.mem x A := by
  by_contra bad
  apply u (h.add Z ax ?_)
  intro C c o e
  exact by_contra fun g => bad ⟨C,c,o,e,fun x m l z => g ⟨x,m,l,z⟩⟩

theorem decide (Z : S.Models ZFC) (b : Cones (S := S) X O R) (e : S.mem o O) (H a : S.Domain) :
    (∃ A, S.mem A F ∧ ∀ x, S.mem x A → Rd_entry_d o x R → Rd_entry_d x a H) ∨
    ∃ c, S.mem c O ∧ Subcone_d (S := S) X R o c ∧
      ∃ A, S.mem A F ∧ ∀ x, S.mem x A → Rd_entry_d c x R → ¬ Rd_entry_d x a H := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ U,u := ⟪x ∈ X | rd_entry0_sat_l(o,x,R) → rd_entry0_sat_l(x,a,H)⟫
  by_cases m : S.mem U F
  · exact .inl ⟨U,m,fun _ d => ((u _).mp d).2⟩
  obtain ⟨C,d,c,f,y⟩ := h.miss Z (fun _ z => ((u _).mp z).1) m
  obtain ⟨x,j,k⟩ := h.hit d f
  have g := h.sub d _ j
  have z : Rd_entry_d o x R := by
    by_contra no
    exact y x j k ((u _).mpr ⟨g,fun l => (no l).elim⟩)
  obtain ⟨v,l,t,r⟩ := b.common e f g z k
  exact .inr ⟨v,l,t,C,d,fun _ q a' h' =>
    y _ q (r _ (h.sub d _ q) a') ((u _).mpr ⟨h.sub d _ q,fun _ => h'⟩)⟩

end Maximal
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
