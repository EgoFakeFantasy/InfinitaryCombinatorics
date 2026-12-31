import Formalizations.UniversalNull.DiagonalRealization

/-! The graph closures of two ground maps compose on all new reals.
Only uniform continuity of the outer ground map is used here. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}

theoremₛ closure_comp
    (comp : ∀ a b c, ent a b f₁ → ent b c f₂ → ent a c f₃)
    (fn : M.IsSetFunctionFromTo pairs f₂ Q Q) (bound : M.IsSetFunctionFromTo pairs f₁ Q Q)
    (unif : Uniform_d M w f₂) (xy : GraphClosure_d M w f₁ x y) (yz : GraphClosure_d M w f₂ y z) :
    GraphClosure_d M w f₃ x z := by
  intro m hm n hn
  obtain_dep ⟨l,hl,mod⟩ := unif n hn
  obtain_dep ⟨a,b,ab,xa,yb⟩ := xy m hm l hl
  obtain_dep ⟨c,d,cd,yc,zd⟩ := yz l hl n hn
  obtain_dep ⟨v,_,bv⟩ := fn.2.2 b (bound.output_mem_of_pairMember ab)
  exact ⟨a,v,comp a b v ab bv,xa,link zd (mod c d b v cd bv (link (flip yc) yb))⟩

theoremₛ pull_comp (comp : ∀ a b c, ent a b f₁ → ent b c f₂ → ent a c f₃)
    (fn : M.IsSetFunctionFromTo pairs f₁ P P) (gn : M.IsSetFunctionFromTo pairs f₂ P P)
    (hn : M.IsSetFunctionFromTo pairs f₃ P P) (xy : Pre_d M P f₂ X Y)
    (yz : Pre_d M P f₁ Y U) : Pre_d M P f₃ X U := by
  intro x
  by_cases hx : M.mem x P
  · obtain_dep ⟨y,hy,e⟩ := fn.2.2 x hx
    obtain_dep ⟨z,_,d⟩ := gn.2.2 y hy
    have c := comp x y z e d
    refine ((read_pre Z fn yz e).trans (read_pre Z gn xy d)).trans
      ⟨fun hz => ⟨hx,z,hz,c⟩,?_⟩
    rintro ⟨_,v,hv,vx⟩
    exact (hn.1.2 _ _ _ vx c) ▸ hv
  exact ⟨fun h => (hx ((yz x).mp h).1).elim,fun h => (hx h.1).elim⟩

theoremₛ realize_parts (hw : M.IsOmega w) (py : pow P w)
    (act : Realizes_d pairs A T f H) :
    ∃ h, M.IsSetFunctionFromTo pairs h P P ∧ Extends_d M w P f h ∧ Pullback_d M P A h H := by
  obtain_dep ⟨_,w',P',h,hw',py',hh⟩ := act
  have ew := Z.1.eq_of_same_members w' w (fun i => ⟨hw'.2 _ hw.1 i,hw.2 _ hw'.1 i⟩)
  subst w'
  have ep := Z.1.eq_of_same_members P' P (fun i => (py' i).trans (py i).symm)
  subst P'
  exact ⟨h,hh⟩

theoremₛ realized_comp (hw : M.IsOmega w) (py : pow P w)
    (comp : ∀ a b c, ent a b f₁ → ent b c f₂ → ent a c f₃)
    (fn : M.IsSetFunctionFromTo pairs f₁ Q Q) (gn : M.IsSetFunctionFromTo pairs f₂ Q Q)
    (unif : Uniform_d M w f₂)
    (one : Realizes_d pairs A T f₁ H₁) (two : Realizes_d pairs A T f₂ H₂)
    (three : Realizes_d pairs A T f₃ H₃) (xy : ent X Y H₂) (yz : ent Y U H₁) : ent X U H₃ := by
  obtain_dep ⟨h₁,n₁,e₁,p₁⟩ := realize_parts Z hw py one
  obtain_dep ⟨h₂,n₂,e₂,p₂⟩ := realize_parts Z hw py two
  obtain_dep ⟨h₃,n₃,e₃,p₃⟩ := realize_parts Z hw py three
  obtain ⟨hx,_,px⟩ := (p₂ X Y).mp xy
  obtain ⟨_,hu,pu⟩ := (p₁ Y U).mp yz
  refine (p₃ X U).mpr ⟨hx,hu,pull_comp Z ?_ n₁ n₂ n₃ px pu⟩
  intro a b c ab bc
  obtain ⟨ha,_,first⟩ := (e₁ a b).mp ab
  obtain ⟨_,hc,second⟩ := (e₂ b c).mp bc
  exact (e₃ a c).mpr ⟨ha,hc,closure_comp Z comp gn fn unif first second⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
