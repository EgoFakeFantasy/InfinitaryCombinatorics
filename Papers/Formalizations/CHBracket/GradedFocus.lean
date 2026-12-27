import Formalizations.CHBracket.GradedSubset

/-!
# Keeping exactly the states with preliminary answers

The projection is restricted along with the set of states. Its
monotonicity in the separative order preserves preliminary density.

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

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Cuts Cuts.Reading
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o Z₀ : S.Domain}

structure Focus (I : kpair_convention_l.Interpretation S)
    (w X B V Z O Q R h D f : S.Domain) : Prop where
  sub : S.MemberSubset D Q
  map : S.IsSetFunctionFromTo I f D B
  read : ∀ x p, Rd_entry_d x p f ↔ S.mem x D ∧ Rd_entry_d x p h
  graded : Graded I w D R
  preliminary : ∀ x p, Rd_entry_d x p f → Preliminary_d (S := S) X B V Z O p
  enter : ∀ x p, Rd_entry_d x p h → Preliminary_d (S := S) X B V Z O p → S.mem x D
  down : ∀ x, S.mem x D → ∀ y, S.mem y Q → Le_d (S := S) w R y x → S.mem y D

include Z in
theoremₛ focus (hw : S.IsOmega w) (pos : Poset_d (S := S) B V)
    (g₀ : Graded pairs w Q R) (fn : S.IsSetFunctionFromTo pairs h Q B)
    (mono : ∀ {x y p q}, Rd_entry_d x p h → Rd_entry_d y q h → Le_d (S := S) w R y x →
      ConeAt_d (S := S) B V p q) (X Z₀ O : S.Domain) :
    ∃ D f, Focus pairs w X B V Z₀ O Q R h D f := by
  obtainₛ D,m := ⟪x ∈ Q | ∃ p ∈ B, rd_entry0_sat_l(x,p,h) ∧ preliminary_sat_l(X,B,V,Z₀,O,p)⟫
  have sub : S.MemberSubset D Q := fun _ u => ((m _).mp u).1
  have down : ∀ x, S.mem x D → ∀ y, S.mem y Q → Le_d (S := S) w R y x → S.mem y D := by
    intro x hx y hy e
    obtain ⟨_,p,_,t,k'⟩ := (m _).mp hx
    obtain ⟨q,hq,u⟩ := fn.2.2 _ hy
    exact (m _).mpr ⟨hy,q,hq,u,preserve_preliminary pos k' (mono t u e)⟩
  obtainₛ f,g,u := ⟪x ∈ D ↦ p ∈ B | rd_entry0_sat_l(x,p,h)⟫ using pairs
  case total =>
    intro x hx
    obtain ⟨p,_,e⟩ := fn.2.2 _ (sub _ hx)
    exact ⟨p,e⟩
  case bound => exact fun _ _ _ e => fn.output_mem_of_pairMember e
  case unique => exact fun _ _ _ _ a b => fn.1.2 _ _ _ a b
  refine ⟨D,f,sub,g,u,Graded.restrict (Z := Z) g₀ hw sub down,?_,?_,down⟩
  · intro x p e
    obtain ⟨hx,v⟩ := (u _ _).mp e
    obtain ⟨_,q,_,l,t⟩ := (m _).mp hx
    exact fn.1.2 _ _ _ l v ▸ t
  intro x p e t
  exact (m _).mpr ⟨fn.input_mem_of_pairMember e,p,fn.output_mem_of_pairMember e,e,t⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
