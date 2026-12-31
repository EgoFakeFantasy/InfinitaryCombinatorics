import Formalizations.CHBracket.ArrayComposition
import Formalizations.CHBracket.ArrayNodes

/-!
# Pulling the node conditions back along an internal level map

All row graphs and the sequence of rows can be cut out of fixed
sets of the model. In particular, formation of a pruned tree uses
no external sequence of choices.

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

set_predicate Copy_d / arrayCopy_m (T Z n x p) in S :=
  ⟪∃ l y, arrayImage_sat_l(Z,n,x,l,y) ∧ arrayNode_sat_l(T,l,y,p)⟫

set_predicate CopyRow_d / arrayCopyRow_m (T Z n F) in S :=
  ⟪∀ x p, rd_entry0_sat_l(x,p,F) ↔ Copy_d(T,Z,n,x,p)⟫

set_predicate Copied_d / arrayCopied_m (T Z A) in S :=
  ⟪∀ n x p, arrayNode_sat_l(A,n,x,p) ↔ Copy_d(T,Z,n,x,p)⟫

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

theorem copy_row (h : Pruning (S := S) π.k w D K Z₀)
    (words : Words_d (S := S) w X) (v : S.IsCartesianProduct (pairing π.z) V X τ.Q)
    (n : S.Domain) : ∃ F, S.MemberSubset F V ∧ CopyRow_d (S := S) T Z₀ n F := by
  have zf' := ZFC.models_zf_l π.z
  obtainₛ F,t := ⟪z ∈ V | ∃ x q, kpair0_sat_l(z,x,q) ∧ arrayCopy_sat_l(T,Z₀,n,x,q)⟫
  have b : Table X τ.Q F (Copy_d (S := S) T Z₀ n) := cut_table (ZF.modelsKP zf') v t
  refine ⟨F,fun _ u => ((t _).mp u).1,fun _ _ => (b.2 _ _).trans
    ⟨fun r => r.2.2,fun r => ⟨?_,?_,r⟩⟩⟩
  · obtain ⟨_,_,c,_⟩ := r
    exact (words _).mpr ⟨_,(h.valid c).1,(h.valid c).2.1⟩
  obtain ⟨_,_,_,g⟩ := r
  exact (v₀.point g).2.2

theorem copy (h : Pruning (S := S) π.k w D K Z₀) :
    ∃ A, Copied_d (S := S) T Z₀ A := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,x,_⟩ := words π.z v₀.omega
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' X τ.Q
  obtainₛ Y,y := ⟪𝒫(V)⟫
  obtain ⟨B,b⟩ := KP.kprod_exists_l kp' w Y
  obtain ⟨C,c⟩ := KP.kprod_exists_l kp' w B
  obtainₛ A,a := ⟪z ∈ C | ∃ n u, kpair0_sat_l(z,n,u) ∧
    ∃ F, kpair0_sat_l(u,n,F) ∧ arrayCopyRow_sat_l(T,Z₀,n,F)⟫
  have f : Table w B A (fun n u => ∃ F, KPair_d S u n F ∧ CopyRow_d (S := S) T Z₀ n F) :=
    cut_table kp' c a
  refine ⟨A,fun n z q => ⟨?_,?_⟩⟩
  · rintro ⟨F,⟨J,u,d,k⟩,e⟩
    obtain ⟨_,_,_,k',t⟩ := (f.2 _ _).mp d
    obtain ⟨_,rfl⟩ := kpair_injective_l _ k k'
    exact (t _ _).mp e
  intro g
  have hn : S.mem n w := by
    obtain ⟨_,_,d,_⟩ := g
    exact (h.valid d).1
  obtain ⟨F,s,t⟩ := v₀.copy_row h x v n
  obtain ⟨u,k⟩ := (pairing π.z).total n F
  have l := (b _).mpr ⟨_,hn,_,(y _).mpr s,k⟩
  exact ⟨F,⟨n,u,(f.2 _ _).mpr ⟨hn,l,F,k,t⟩,k⟩,(t _ _).mpr g⟩

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
