import Formalizations.CHBracket.FactorJoin

/-!
# Two disjoint refinements with unchanged prefix

The first choice includes a witness to a possible second choice. This
allows two uses of the unary maximum principle in the actual name pool.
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀

set_predicate Other_d / otherBranch_m (A T p q z) in S :=
  ⟪entry_sat_l(z,p,T) ∧ apartRows_sat_l(A,T,q,z)⟫

set_predicate One_d / oneBranch_m (A T p q z) in S :=
  ⟪entry_sat_l(z,p,T) ∧ entry_sat_l(z,q,T) ∧
    (∃ y ∈ A, otherBranch_sat_l(A,T,p,z,y))⟫

abbrev First : Relation := fun M => One_d (S := M)

theorem First_formula : ∃ φ, Defines φ First := by
  let φ : UnarySchema 4 := {
    code := closedₛ oneBranch_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  refine ⟨φ,?_⟩
  intro M h η v
  exact (φ.denote_iff η v).trans (oneBranch_sat_l h (η.push v) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)

abbrev Other : Relation := fun M => Other_d (S := M)

theorem Other_formula : ∃ φ, Defines φ Other := by
  let φ : UnarySchema 4 := {
    code := closedₛ otherBranch_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  refine ⟨φ,?_⟩
  intro M h η v
  exact (φ.denote_iff η v).trans (otherBranch_sat_l h (η.push v) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)

theorem split (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) :
    ∃ q r, S.mem q D ∧ S.mem r D ∧ S.IsRestrictionOf I x q γ ∧
      S.IsRestrictionOf I x r γ ∧ Entry_d S q p V ∧ Entry_d S r p V ∧
      Apart_d (S := S) D V q r := by
  obtain ⟨φ,d⟩ := First_formula
  have good : ∀ U, Generic_d S B R B U → U x → ∀ Q' T' a' b',
      Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
      Qval_d S B R B U s a' → Qval_d S B R B U s b' →
      ∃ c', (J₀.extension U).mem c' Q' ∧ First (J₀.extension U) Q' T' a' b' c' := by
    intro U gen gx Q' T' a' b' vQ vT vs vt
    obtain ⟨w,X,L,hw,o⟩ := sacks U gen _ _ vQ vT
    obtain ⟨v,hv,e,y,m,j,k⟩ := tree_split (preserves_zfc_l J₀.start.order J₀.z gen)
      hw o (f.member gen gx vQ vs)
    have ab := qval_unique_l vs vt
    subst b'
    exact ⟨v,hv,e,e,y,m,j,k⟩
  obtain ⟨t,q,g,u⟩ := J₀.select _ d f.pre f.name f.name good
  obtain ⟨ψ,c⟩ := Other_formula
  obtain ⟨z,r,h,v⟩ := J₀.select _ c f.pre f.name g.name
    (fun U gen gx _ _ _ _ vQ vT vs vt => (u U gen gx _ _ _ _ _ vQ vT vs vs vt).2.2)
  have xx := J₀.start.order.refl _ f.pre
  refine ⟨q,r,g.row,h.row,g.cut,h.cut,g.test f xx ?_,h.test f xx ?_,g.apart_of_values h ?_⟩
  · intro U gen gx T' b' a' vT vt vs
    obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
    exact (u U gen gx _ _ _ _ _ vQ vT vs vs vt).1
  · intro U gen gx T' c' a' vT vz vs
    obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
    obtain ⟨b',vt⟩ := name_value_l (R := R) (z := B) (U := U) g.name
    exact (v U gen gx _ _ _ _ _ vQ vT vs vt vz).1
  intro U gen gx Q' T' b' c' vQ vT vt vz
  obtain ⟨a',vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
  exact (v U gen gx _ _ _ _ _ vQ vT vs vt vz).2

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
