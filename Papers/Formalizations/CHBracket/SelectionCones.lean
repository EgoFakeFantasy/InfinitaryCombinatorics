import Formalizations.CHBracket.SelectionCoordinates
import Formalizations.CHBracket.ArrayOrientation

/-!
# Common first-coordinate cylinders

The points are ordered pairs of first addresses in increasing
lexicographic order. Both addresses must extend the same prefix.
The family of prefixes is internally countable.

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

set_predicate Cone_d / selectionCone_m (w A o) in S :=
  ⟪∃ n ∈ w, ∃ s, kpair0_sat_l(o,n,s) ∧ s ⊆ n ∧ s ⊆ A⟫

set_predicate Point_d / selectionPoint_m (A K α p) in S :=
  ⟪∃ u v, kpair0_sat_l(p,u,v) ∧ u ⊆ A ∧ v ⊆ A ∧ arrayBefore_sat_l(K,α,u,v)⟫

set_predicate Contains_d / selectionContains_m (o p) in S :=
  ⟪∃ n s u v, kpair0_sat_l(o,n,s) ∧ kpair0_sat_l(p,u,v) ∧
    historyTrunc_sat_l(n,u,s) ∧ historyTrunc_sat_l(n,v,s)⟫

structure Cylinders (w A K α X O R : S.Domain) : Prop where
  point : ∀ p, S.mem p X ↔ Point_d (S := S) A K α p
  cone : ∀ o, S.mem o O ↔ Cone_d (S := S) w A o
  sets : Table O X R (Contains_d (S := S))

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem cones : ∃ O, (∀ o, S.mem o O ↔ Cone_d (S := S) w A o) ∧
    S.CardinalLessOrEqual (pairing h.z) O w := by
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,a,b⟩ := words h.z h.hw
  obtain ⟨P,c⟩ := KP.kprod_exists_l kp' w X
  obtainₛ O,e := ⟪o ∈ P | selectionCone_sat_l(w,A,o)⟫
  have g : ∀ o, S.mem o O ↔ Cone_d (S := S) w A o := by
    refine fun o => (e _).trans ⟨And.right,fun l => ⟨?_,l⟩⟩
    obtain ⟨n,hn,s,j,t,_⟩ := l
    exact (c _).mpr ⟨n,hn,s,(a _).mpr ⟨n,hn,t⟩,j⟩
  have u := ZF.countable_product_l (pairing h.z) zf' h.hw
    (ZF.exists_inclusionInjection zf' _ (fun _ l => l)) b c
  exact ⟨O,g,le_comp zf' (ZF.exists_inclusionInjection zf' _ (fun _ m => ((e _).mp m).1)) u⟩

theorem cylinders : ∃ X O R, Cylinders (S := S) w A K α X O R ∧
    S.CardinalLessOrEqual (pairing h.z) O w := by
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨O,a,b⟩ := h.cones
  obtainₛ U,u := ⟪𝒫(A)⟫
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' U U
  obtainₛ X,x := ⟪p ∈ V | selectionPoint_sat_l(A,K,α,p)⟫
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp' O X
  obtainₛ R,r := ⟪z ∈ T | ∃ o p, kpair0_sat_l(z,o,p) ∧ selectionContains_sat_l(o,p)⟫
  refine ⟨X,O,R,⟨fun _ => (x _).trans ⟨And.right,fun d => ⟨?_,d⟩⟩,a,cut_table kp' t r⟩,b⟩
  obtain ⟨s,l,j,e,f,_⟩ := d
  exact (v _).mpr ⟨_,(u _).mpr e,_,(u _).mpr f,j⟩

theorem dense (b : Cylinders (S := S) w A K α X O R) : Dense_d (S := S) O R X := by
  have kp' := ZF.modelsKP (ZFC.models_zf_l h.z)
  intro o ho
  obtain ⟨n,hn,s,l,sn,sa⟩ := (b.cone _).mp ho
  obtain ⟨r,hr,nr,e⟩ := h.first _ hn
  have rn : ¬ S.mem r n := fun z => KP.mem_irrefl_d kp' _ ((h.ow.mem hr).transitive _ nr _ z)
  obtain ⟨t,u⟩ := KP.exists_insert kp' s r
  have ta : S.MemberSubset t A := fun _ m =>
    ((u _).mp m).elim (fun f => sa _ f) (fun f => f.symm ▸ (h.initial _).mpr e)
  have ts : Trunc_d (S := S) n t s := by
    intro j
    refine ⟨fun v => ⟨(u _).mpr (.inl v),sn _ v⟩,fun v =>
      ((u _).mp v.1).resolve_right ?_⟩
    rintro rfl
    exact rn v.2
  have o' : Before_d (S := S) K α s t := by
    refine ⟨r,e,fun m => rn (sn _ m),(u _).mpr (.inr rfl),?_⟩
    intro j jr _
    exact ((u _).trans (or_iff_left (by rintro rfl; exact KP.mem_irrefl_d kp' _ jr))).symm
  obtain ⟨p,c⟩ := (pairing h.z).total s t
  have j := (b.point _).mpr ⟨s,t,c,sa,ta,o'⟩
  exact ⟨p,j,(b.sets.2 _ _).mpr ⟨ho,j,n,s,s,t,l,c,trunc_id sn,ts⟩⟩

end Coordinates
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
