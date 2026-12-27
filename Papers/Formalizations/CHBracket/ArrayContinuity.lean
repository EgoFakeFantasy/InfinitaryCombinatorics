import Formalizations.CHBracket.ArrayCylinders

/-!
# A continuous internal coloring off first-coordinate equality

A single set of triples is the graph of the coloring. Its domain
consists of pairs of subsets of omega with different first addresses.
Constancy on rectangles is stated directly in terms of finite prefixes.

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

structure Continuous (w α K d C : S.Domain) : Prop where
  domain : ∀ x y, (∃ a, Pool.Triple_d (S := S) C x y a) ↔
    S.MemberSubset x w ∧ S.MemberSubset y w ∧ Differ_d (S := S) K α x y
  range : ∀ {x y a}, Pool.Triple_d (S := S) C x y a → S.mem a d
  unique : ∀ {x y a b}, Pool.Triple_d (S := S) C x y a → Pool.Triple_d (S := S) C x y b → a = b
  cylinders : ∀ {x y a}, Pool.Triple_d (S := S) C x y a →
    ∃ n u v, S.mem n w ∧ Trunc_d (S := S) n x u ∧ Trunc_d (S := S) n y v ∧
      Differ_d (S := S) K α u v ∧
      ∀ s t, S.MemberSubset s w → S.MemberSubset t w →
        Trunc_d (S := S) n s u → Trunc_d (S := S) n t v → Pool.Triple_d (S := S) C s t a

def Represents (w α H K T C : S.Domain) :=
  ∀ x y a, Pool.Triple_d (S := S) C x y a ↔
    S.MemberSubset x w ∧ S.MemberSubset y w ∧ Color_d (S := S) α H K T x y a

theorem graph (Z : S.Models ZFC) (part : Partition_d (S := S) d B V H) (w α K T : S.Domain) :
    ∃ C, Represents (S := S) w α H K T C := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ X,l := ⟪𝒫(w)⟫
  obtain ⟨Y,u⟩ := KP.kprod_exists_l kp' X X
  obtain ⟨W,g⟩ := KP.kprod_exists_l kp' Y d
  obtainₛ C,c := ⟪z ∈ W | ∃ p a, kpair0_sat_l(z,p,a) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ arrayColor_sat_l(α,H,K,T,x,y,a)⟫
  have e : Table Y d C (fun p a => ∃ x y, KPair_d S p x y ∧ Color_d (S := S) α H K T x y a) :=
    cut_table kp' g c
  refine ⟨C,fun x y a => ⟨?_,?_⟩⟩
  · rintro ⟨p,k,b⟩
    obtain ⟨m,_,_,_,k',o⟩ := (e.2 _ _).mp b
    obtain ⟨_,s,_,t,k₀⟩ := (u _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k k'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k k₀
    exact ⟨(l _).mp s,(l _).mp t,o⟩
  rintro ⟨s,t,o⟩
  obtain ⟨p,k⟩ := (pairing Z).total x y
  exact ⟨p,k,(e.2 _ _).mpr ⟨(u _).mpr ⟨_,(l _).mpr s,_,(l _).mpr t,k⟩,
    palette part o,x,y,k,o⟩⟩

theorem ReadingTree.continuous (v₀ : ReadingTree τ g₀ H p K T)
    (sq : Square (S := S) τ.Q π.R B V) (part : Partition_d (S := S) d B V H)
    (c : Represents (S := S) w τ.α H K T C) : Continuous (S := S) w τ.α K d C := by
  refine ⟨fun x y => ⟨?_,?_⟩,fun e => palette part ((c _ _ _).mp e).2.2,
    fun e f => v₀.coherent sq part ((c _ _ _).mp e).2.2 ((c _ _ _).mp f).2.2,?_⟩
  · rintro ⟨a,e⟩
    obtain ⟨s,t,g⟩ := (c _ _ _).mp e
    exact ⟨s,t,color_diff g⟩
  · rintro ⟨s,t,f⟩
    obtain ⟨a,e⟩ := v₀.colored f
    exact ⟨a,(c _ _ _).mpr ⟨s,t,e⟩⟩
  intro x y a l
  obtain ⟨_,_,n,u,v,s,t,e⟩ := (c _ _ _).mp l
  exact ⟨n,u,v,v₀.decision_depth e,s,t,e.1,fun _ _ b g r h =>
    (c _ _ _).mpr ⟨b,g,n,u,v,r,h,e⟩⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
