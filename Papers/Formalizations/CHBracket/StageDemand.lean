import Formalizations.CHBracket.StageBook
import Formalizations.CHBracket.GradeRectangle

/-!
# Every finite stage can meet all earlier support requests

A request from p at time n covers the first n entries of the fixed
enumeration of p, to every positive depth below n.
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

set_predicate Request_d / stageRequest_m (E U n p A) in S :=
  ⟪∀ f, rd_entry0_sat_l(p,f,U) → ∀ r ∈ n, ∀ i ∈ E, rd_entry0_sat_l(r,i,f) →
    ∀ m ∈ n, ∀ x ∈ m, rd_entry0_sat_l(i,m,A)⟫

namespace Grades
variable (g₀ : Grades π w)

abbrev Request (U n p A) := Request_d (S := S) g₀.E U n p A
def Space (X : S.Domain) :=
  ∀ A, S.mem A X ↔ g₀.Mask A ∧ Finite_d (pairing π.z) w A
abbrev Budget (A) := g₀.Mask A ∧ Finite_d (pairing π.z) w A

theorem space : ∃ X, g₀.Space X := by
  have z := ZFC.models_zf_l π.z
  let E := g₀.E
  obtain ⟨D,d⟩ := KP.kprod_exists_l (ZF.modelsKP z) E w
  obtainₛ Y,b := ⟪𝒫(D)⟫
  obtainₛ X,t := ⟪A ∈ Y | gradeMask_sat_l(w,E,A) ∧ finite_sat_l(w,A)⟫ using (pairing π.z)
  refine ⟨X,fun A => ⟨fun m => ((t _).mp m).2,?_⟩⟩
  intro h
  refine (t _).mpr ⟨(b _).mpr ?_,h⟩
  intro x hx
  obtain ⟨i,k,n,l,o,_⟩ := h.1.1 _ hx
  exact (d _).mpr ⟨i,k,n,l,o⟩

theorem budget_union (hw : S.IsOmega w) (a : g₀.Budget A) (b : g₀.Budget B) :
    ∃ C, g₀.Budget C ∧ S.MemberSubset A C ∧ S.MemberSubset B C := by
  have zf' := ZFC.models_zf_l π.z
  obtainₛ C,c := ⟪A ∪ B⟫
  have s : S.MemberSubset A C := fun _ l => (c _).mpr (.inl l)
  have t : S.MemberSubset B C := fun _ l => (c _).mpr (.inr l)
  refine ⟨C,⟨⟨fun _ h => ((c _).mp h).elim (a.1.1 _) (b.1.1 _),?_⟩,
    ZF.finite_union_l _ zf' hw a.2 b.2 c⟩,s,t⟩
  rintro i m n l ⟨x,v,h⟩ r rn y yr
  rcases (c _).mp h with u|u
  · obtain ⟨z,k,e⟩ := a.1.2 _ m _ l ⟨_,v,u⟩ _ rn _ yr
    exact ⟨_,k,s _ e⟩
  obtain ⟨z,k,e⟩ := b.1.2 _ m _ l ⟨_,v,u⟩ _ rn _ yr
  exact ⟨_,k,t _ e⟩

theorem request (hw : S.IsOmega w) (book : π.Book w U) (hn : S.mem n w)
    (hp : π.Has p) : ∃ A, g₀.Budget A ∧ g₀.Request U n p A := by
  obtain ⟨X,f₀,t⟩ := book.initial hw hp hn
  obtain ⟨A,h,l,u⟩ := g₀.rectangle hw hn f₀
  exact ⟨A,⟨h,l⟩,fun f e r v i ei j m mn x k₀ =>
    (u _ _).mpr ⟨ei,t f r i e v j,.inl mn,x,k₀⟩⟩

theorem request_mono (e : g₀.Request U n p A) (v : S.MemberSubset A C) :
    g₀.Request U n p C := by
  intro f a r b i hi g m mn x xm
  obtain ⟨z,t,k₀⟩ := e _ a _ b _ hi g _ mn _ xm
  exact ⟨_,t,v _ k₀⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
