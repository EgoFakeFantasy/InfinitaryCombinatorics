import Formalizations.CHBracket.SelectionCones

/-!
# Nested cylinders of ordered pairs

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

namespace Cylinders
variable (cyl : Cylinders (S := S) w A K α X O R)
include cyl

theorem decode (p₀ : S.mem p X) (e : KPair_d S p u v) :
    S.MemberSubset u A ∧ S.MemberSubset v A ∧ Before_d (S := S) K α u v := by
  obtain ⟨_,_,d,t⟩ := (cyl.point _).mp p₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ e d
  exact t

theorem address (v : Rd_entry_d o p R) (c : KPair_d S o n s) (e : KPair_d S p x y) :
    Trunc_d (S := S) n x s ∧ Trunc_d (S := S) n y s := by
  obtain ⟨_,_,_,_,_,_,l,f,t⟩ := (cyl.sets.2 _ _).mp v
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c l
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ e f
  exact t

theorem restricts (a : S.mem o O) (b : KPair_d S o n s) (f : KPair_d S c m t)
    (sub : S.MemberSubset n m) (e : Trunc_d (S := S) n t s) : Subcone_d (S := S) X R o c := by
  intro p hp v
  obtain ⟨x,y,j,_⟩ := (cyl.point _).mp hp
  obtain ⟨u,g⟩ := cyl.address v f j
  exact (cyl.sets.2 _ _).mpr ⟨a,hp,n,s,x,y,b,j,trunc_comp sub u e,trunc_comp sub g e⟩

theorem cones (h : Coordinates (S := S) w k α K A B) : Cones (S := S) X O R := by
  refine ⟨?_,h.dense cyl,?_⟩
  · obtain ⟨n,e,m⟩ := h.hw.1.1
    obtain ⟨u,l⟩ := (pairing h.z).total n n
    exact ⟨u,(cyl.cone _).mpr ⟨n,m,n,l,fun _ a => a,fun _ t => (e _ t).elim⟩⟩
  intro o c p a b hp u v
  obtain ⟨n,hn,s,i,_⟩ := (cyl.cone _).mp a
  obtain ⟨m,hm,t,j,_⟩ := (cyl.cone _).mp b
  obtain ⟨x,y,l,_⟩ := (cyl.point _).mp hp
  have xs := (cyl.address u i l).1
  have xt := (cyl.address v j l).1
  rcases h.ow.compare_eq_l h.z.1 hn hm with rfl|nm|mn
  · obtain rfl := prefix_unique h.z xs xt
    obtain rfl := (pairing h.z).unique i j
    exact ⟨_,a,fun _ _ e => e,fun _ _ e => e⟩
  · have d := (h.ow.mem hm).transitive.memberSubset nm
    exact ⟨_,b,cyl.restricts a i j d (trunc_between d xt xs),fun _ _ e => e⟩
  have d := (h.ow.mem hn).transitive.memberSubset mn
  exact ⟨_,a,fun _ _ e => e,cyl.restricts b j i d (trunc_between d xs xt)⟩

end Cylinders
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
