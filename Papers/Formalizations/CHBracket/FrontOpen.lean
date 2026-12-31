import Formalizations.CHBracket.FrontNeighborhoods
import Formalizations.CHBracket.FrontDecision

/-!
# Downward closure of terminal tests on the actual product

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
open Reading
namespace TailSystem
variable (τ : TailSystem π)
open Independent
variable {Q : S.Domain}

theorem test_below (sq : Square (S := S) τ.Q π.R B V) (order : Poset_d (S := S) B V)
    (j : Independent.Join_d (S := S) B V H W U) (hp : S.mem p τ.Q)
    (hq : S.mem q τ.Q) (qp : π.Le q p) (t : τ.Test X K Z₀ F G r U p) :
    τ.Test X K Z₀ F G r U q := by
  obtain ⟨l,m,⟨a,y,z,v⟩,s⟩ := t
  refine ⟨l,m,⟨a,y,z,π.trans (τ.has hq) (τ.has hp) (τ.has y) qp v⟩,s.imp_left ?_⟩
  intro d x hx b t' o
  obtain ⟨b',o'⟩ := (pairing π.z).total x p
  have hb := (sq.pairs _).mpr ⟨x,hx,q,hq,o⟩
  obtain ⟨hb',e⟩ := (j _).mp (d _ hx b _ o')
  have le := (sq.le hb hb' o o').mpr ⟨π.refl (τ.has hx),qp⟩
  exact (j _).mpr ⟨hb,fun _ m' l' => e _ m' (order.2.1 _ m' _ hb _ hb' l' le)⟩

theorem resolve (hw : S.IsOmega w) (comb : π.Combines) (iv : g₀.Intervals)
    (sq : Square (S := S) τ.Q π.R B V) (order : Poset_d (S := S) B V)
    (j : Independent.Join_d (S := S) B V H W U) (hp : S.mem p τ.Q)
    (b : g₀.Budget A) (back : g₀.BackOf τ.α A)
    (direct : τ.DirectedTests X K Z₀ F G Y U)
    (d : ∀ q, S.mem q τ.Q → π.Le q p →
      ∃ s, S.mem s τ.Q ∧ π.Le s q ∧ ∃ r, S.mem r Y ∧ τ.Test X K Z₀ F G r U s) :
    ∃ r, S.mem r Y ∧ τ.Meets g₀ p A (τ.Test X K Z₀ F G r U) := by
  have zf' := ZFC.models_zf_l π.z
  let Q := τ.Q
  let R := π.R
  obtainₛ D,t := ⟪s ∈ Q | ∃ r ∈ Y, frontTerminal_sat_l(X,K,Q,R,Z₀,F,G,r,U,s)⟫
  have op : τ.Down D := by
    intro v m x s y l
    obtain ⟨_,r,e,c⟩ := (t _).mp x
    exact (t _).mpr ⟨y,r,e,τ.test_below sq order j m y l c⟩
  obtain ⟨s,ms,v,a,ga,L,u,e⟩ := τ.decide_on hw comb iv b back op p hp (by
    intro q m l
    obtain ⟨s,y,w',o⟩ := d q m l
    exact ⟨s,y,w',(t _).mpr ⟨y,o⟩⟩)
  obtain ⟨r,y,l⟩ := τ.neighborhood hw u.1 direct (by
    intro q _ C m z
    exact ((t _).mp ((u.2.2 _ _ m).2.2.2.2.1 z)).2)
  refine ⟨r,y,s,ms,v,a,L,g₀.branches hw τ.cut b back u,e,?_⟩
  intro q C m z
  have l' := u.2.2 _ _ m
  exact l _ ((τ.live _).mpr ⟨l'.1,_,ga,l'.2.1⟩) _ m z

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
