import Formalizations.CHBracket.ArrayPruning
import Formalizations.CHBracket.ArrayWords

/-!
# Composing prunings inside the model

An intermediate level can have a different depth from either
endpoint. Its depth is common to all histories on that level.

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

set_predicate Composite_d / arrayComposite_m (F G n x l y) in S :=
  ⟪∃ m t, arrayImage_sat_l(F,n,x,m,t) ∧ arrayImage_sat_l(G,m,t,l,y)⟫

def Composition (F G Z : S.Domain) :=
  ∀ n x l y, Image_d (S := S) Z n x l y ↔ Composite_d (S := S) F G n x l y

theorem coded_images (Z : S.Models ZFC)
    (v : S.IsCartesianProduct (pairing Z) V w X) (a : Words_d (S := S) w X)
    {R₀ : S.Domain → S.Domain → S.Domain → S.Domain → Prop}
    (rel : Table V V G (fun u r => ∃ n x l y, KPair_d S u n x ∧ KPair_d S r l y ∧ R₀ n x l y))
    (small : ∀ n x l y, R₀ n x l y → S.mem n w ∧ S.MemberSubset x n ∧
      S.mem l w ∧ S.MemberSubset y l) :
    ∀ n x l y, Image_d (S := S) G n x l y ↔ R₀ n x l y := by
  intro n x l y
  constructor
  · rintro ⟨u,r,b,c,t⟩
    obtain ⟨_,_,_,_,_,_,b',c',d⟩ := (rel.2 _ _).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ b b'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c c'
    exact d
  intro d
  obtain ⟨hn,sx,hl,sy⟩ := small _ _ _ _ d
  obtain ⟨u,b⟩ := (pairing Z).total n x
  obtain ⟨r,c⟩ := (pairing Z).total l y
  exact ⟨u,r,b,c,(rel.2 _ _).mpr ⟨(v _).mpr ⟨_,hn,_,(a _).mpr ⟨_,hn,sx⟩,b⟩,
    (v _).mpr ⟨_,hl,_,(a _).mpr ⟨_,hl,sy⟩,c⟩,n,x,l,y,b,c,d⟩⟩

theorem composition (Z : S.Models ZFC) (hw : S.IsOmega w)
    (f : Pruning (S := S) k w D E F) (g : Pruning (S := S) k w E K G) :
    ∃ A, Composition (S := S) F G A := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,a,_⟩ := words Z hw
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' w X
  obtain ⟨Y,t⟩ := KP.kprod_exists_l kp' V V
  obtainₛ A,b := ⟪z ∈ Y | ∃ u r, kpair0_sat_l(z,u,r) ∧ ∃ n x l y,
    kpair0_sat_l(u,n,x) ∧ kpair0_sat_l(r,l,y) ∧ arrayComposite_sat_l(F,G,n,x,l,y)⟫
  refine ⟨A,coded_images Z v a (R₀ := Composite_d (S := S) F G) (cut_table kp' t b) ?_⟩
  rintro _ _ _ _ ⟨_,_,c,d⟩
  exact ⟨(f.valid c).1,(f.valid c).2.1,(g.valid d).2.2.1,(g.valid d).2.2.2.1⟩

theorem compose (ow : S.IsOrdinal w) (f : Pruning (S := S) k w D E F)
    (g : Pruning (S := S) k w E K G) (a : Composition (S := S) F G A) :
    Pruning (S := S) k w D K A := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro n hn x sx
    obtain ⟨m,y,b⟩ := f.get hn sx
    obtain ⟨l,z,c⟩ := g.get (f.valid b).2.2.1 (f.valid b).2.2.2.1
    exact ⟨_,_,(a _ _ _ _).mpr ⟨_,_,b,c⟩⟩
  · intro n x l y h
    obtain ⟨m,t,b,c⟩ := (a _ _ _ _).mp h
    obtain ⟨hn,sx,_,_,nm⟩ := f.valid b
    obtain ⟨_,_,hl,sy,ml⟩ := g.valid c
    refine ⟨hn,sx,hl,sy,?_⟩
    rcases nm with rfl|u
    · exact ml
    rcases ml with rfl|v
    · exact .inr u
    exact .inr ((ow.mem hl).transitive _ v _ u)
  · intro n x y l m u v p q
    obtain ⟨_,_,b,c⟩ := (a _ _ _ _).mp p
    obtain ⟨_,_,d,e⟩ := (a _ _ _ _).mp q
    obtain rfl := f.same b d
    refine ⟨g.same c e,?_⟩
    rintro rfl
    obtain rfl := (f.unique b d).2
    exact (g.unique c e).2
  · intro n x l u m y r v p q nm
    obtain ⟨_,_,b,c⟩ := (a _ _ _ _).mp p
    obtain ⟨_,_,d,e⟩ := (a _ _ _ _).mp q
    have l := f.grows b d nm
    have z := g.grows c e l.1
    exact ⟨z.1,fun t => z.2 (l.2 t)⟩
  intro n x y l u v p q i ik h
  obtain ⟨_,_,b,c⟩ := (a _ _ _ _).mp p
  obtain ⟨_,_,d,e⟩ := (a _ _ _ _).mp q
  obtain rfl := f.same b d
  have r := f.aligned b d ik h
  exact ⟨g.aligned c e ik r,fun z => g.before c e ik r (f.before b d ik h z)⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
