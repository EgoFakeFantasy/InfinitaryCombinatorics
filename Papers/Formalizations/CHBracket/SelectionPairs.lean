import Formalizations.CHBracket.SelectionNested
import Formalizations.CHBracket.ArrayContinuity

/-!
# Encoding both directed colors

For a fixed tail address y, compare the two points with first
addresses u and v and common tail y. The ordered color pair is
treated as one member of a finite palette.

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

set_predicate Union_d / selectionUnion_m (z x y) in S :=
  ⟪∀ r, r ∈ z ↔ r ∈ x ∨ r ∈ y⟫

set_predicate Both_d / selectionBoth_m (C u v y a b) in S :=
  ⟪∃ s t, Union_d(s,u,y) ∧ Union_d(t,v,y) ∧
    Pool.triple_sat_l(C,s,t,a) ∧ Pool.triple_sat_l(C,t,s,b)⟫

set_predicate PairColor_d / selectionPairColor_m (C y p c) in S :=
  ⟪∃ u v a b, kpair0_sat_l(p,u,v) ∧ kpair0_sat_l(c,a,b) ∧ Both_d(C,u,v,y,a,b)⟫

theorem both_colors (d : PairColor_d (S := S) C y p c)
    (j : KPair_d S p u v) (l : KPair_d S c a b) : Both_d (S := S) C u v y a b := by
  obtain ⟨_,_,_,_,m,n,t⟩ := d
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ j m
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ l n
  exact t

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem pair_diff (sy : S.MemberSubset y B) (e : Before_d (S := S) K α u v)
    (s₀ : S.IsUnionOfTwo s u y) (t₀ : S.IsUnionOfTwo t v y) :
    Differ_d (S := S) K α s t ∧ Differ_d (S := S) K α t s := by
  obtain ⟨r,j,ne⟩ := before_diff e
  have g : ¬ (S.mem r s ↔ S.mem r t) :=
    fun a => ne ((h.union_first sy s₀ j).symm.trans (a.trans (h.union_first sy t₀ j)))
  exact ⟨⟨r,j,g⟩,r,j,fun a => g a.symm⟩

theorem pair_color (c : Arrays.Continuous (S := S) w α K d C) (sy : S.MemberSubset y B)
    (p₀ : Point_d (S := S) A K α p) :
    ∃ z a b, KPair_d S z a b ∧ S.mem a d ∧ S.mem b d ∧ PairColor_d (S := S) C y p z := by
  have zf' := ZFC.models_zf_l h.z
  obtain ⟨u,v,j,su,sv,e⟩ := p₀
  obtainₛ s,f := ⟪u ∪ y⟫
  obtainₛ t,g := ⟪v ∪ y⟫
  have sw := h.united su sy f
  have tw := h.united sv sy g
  obtain ⟨l,m⟩ := h.pair_diff sy e f g
  obtain ⟨a,i⟩ := (c.domain _ _).mpr ⟨sw,tw,l⟩
  obtain ⟨b,r⟩ := (c.domain _ _).mpr ⟨tw,sw,m⟩
  obtain ⟨z,k'⟩ := (pairing h.z).total a b
  exact ⟨z,a,b,k',c.range i,c.range r,u,v,a,b,j,k',s,t,f,g,i,r⟩

theorem color_table (c : Arrays.Continuous (S := S) w α K d C)
    (cyl : Cylinders (S := S) w A K α X O R) (pw : S.IsPowerSetOf Y B)
    (prod : S.IsCartesianProduct (pairing h.z) D d d) :
    ∃ H, (∀ y, S.mem y Y → ∀ x, S.mem x X →
        ∃ a, S.mem a D ∧ Pool.Triple_d (S := S) H y x a) ∧
      ∀ y x a, Pool.Triple_d (S := S) H y x a → PairColor_d (S := S) C y x a := by
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨U,u⟩ := KP.kprod_exists_l kp' Y X
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' U D
  obtainₛ H,t := ⟪z ∈ V | ∃ q a, kpair0_sat_l(z,q,a) ∧ ∃ y x, kpair0_sat_l(q,y,x) ∧
    selectionPairColor_sat_l(C,y,x,a)⟫
  have g : Table U D H (fun q a => ∃ y x, KPair_d S q y x ∧ PairColor_d (S := S) C y x a) :=
    cut_table kp' v t
  refine ⟨H,?_,?_⟩
  · intro y my x mx
    obtain ⟨a,b,c',l,r,s,e⟩ := h.pair_color c ((pw _).mp my) ((cyl.point _).mp mx)
    obtain ⟨q,m⟩ := (pairing h.z).total y x
    have f := (prod _).mpr ⟨_,r,_,s,l⟩
    exact ⟨a,f,q,m,(g.2 _ _).mpr ⟨(u _).mpr ⟨y,my,x,mx,m⟩,f,y,x,m,e⟩⟩
  rintro y x a ⟨q,l,n⟩
  obtain ⟨_,_,_,_,f,b⟩ := (g.2 _ _).mp n
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ l f
  exact b

end Coordinates
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
