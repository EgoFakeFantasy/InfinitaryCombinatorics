import Formalizations.CHBracket.FactorChoice
import Formalizations.CHBracket.TreeBranches

/-!
# Joining two incompatible conditions over the same prefix

The lower bound on a test condition in a fiber is lifted back using
the two-step common-refinement lemma. We separately test minimality
over all prefixes, including weaker ones.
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

abbrev Upper : Relation := fun M => Cuts.Join_d (S := M)

theorem Upper_formula : ∃ φ, Defines φ Upper := by
  let φ : UnarySchema 4 := {
    code := closedₛ Cuts.branchJoin_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  refine ⟨φ,?_⟩
  intro M h η v
  exact (φ.denote_iff η v).trans (Cuts.branchJoin_sat_l h (η.push v) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)

theorem join_of_holds (f : J₀.Cell x s p) (g : J₀.Cell x t q) (h : J₀.Cell x z r)
    (u : J₀.Holds Upper x s t z) : Cuts.Join_d (S := S) D V p q r := by
  have ap : Apart_d (S := S) D V p q := by
    apply f.apart_of_values g
    intro U gen gx Q' T' a' b' vQ vT vs vt
    obtain ⟨c',vz⟩ := name_value_l (R := R) (z := B) (U := U) h.name
    exact (u U gen gx _ _ _ _ _ vQ vT vs vt vz).1.2.2.1
  have xx := J₀.start.order.refl _ f.pre
  refine ⟨⟨f.test h xx ?_,g.test h xx ?_,ap,?_⟩,?_⟩
  · intro U gen gx T' a' c' vT vs vz
    obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
    obtain ⟨b',vt⟩ := name_value_l (R := R) (z := B) (U := U) g.name
    exact (u U gen gx _ _ _ _ _ vQ vT vs vt vz).1.1
  · intro U gen gx T' b' c' vT vt vz
    obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
    obtain ⟨a',vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
    exact (u U gen gx _ _ _ _ _ vQ vT vs vt vz).1.2.1
  · intro w hw wr
    obtain ⟨y,v,k⟩ := J₀.read hw
    obtain ⟨U,gen,gy⟩ := J₀.through k.pre
    have gx := gen.upward _ _ gy h.pre ((k.order h).mp wr).1
    obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
    obtain ⟨a',vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
    obtain ⟨b',vt⟩ := name_value_l (R := R) (z := B) (U := U) g.name
    obtain ⟨c',vz⟩ := name_value_l (R := R) (z := B) (U := U) h.name
    obtain ⟨v',vv⟩ := name_value_l (R := R) (z := B) (U := U) k.name
    obtain ⟨j,m,jv,e⟩ := (u U gen gx _ _ _ _ _ vQ vT vs vt vz).1.2.2.2 _
      (k.member gen gy vQ vv) (k.le h wr gen gy vT vv vz)
    rcases e with e | e
    · obtain ⟨l,hl,lw,lp⟩ := k.common f gen gy gx vQ vT vv vs m jv e
      exact ⟨l,hl,lw,.inl lp⟩
    obtain ⟨l,hl,lw,lq⟩ := k.common g gen gy gx vQ vT vv vt m jv e
    exact ⟨l,hl,lw,.inr lq⟩
  intro w hw pw qw
  obtain ⟨y,v,k⟩ := J₀.read hw
  have xy := ((f.order k).mp pw).1
  apply h.test k xy
  intro U gen gx T' c' v' vT vz vv
  have gy := gen.upward _ _ gx k.pre xy
  obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
  obtain ⟨a',vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
  obtain ⟨b',vt⟩ := name_value_l (R := R) (z := B) (U := U) g.name
  exact (u U gen gx _ _ _ _ _ vQ vT vs vt vz).2 _ (k.member gen gy vQ vv)
    (f.le k pw gen gx vT vs vv) (g.le k qw gen gx vT vt vv)

theorem join_witness (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell x t q)
    (ap : Apart_d (S := S) D V p q) :
    ∃ z r, J₀.Cell x z r ∧ J₀.Holds Upper x s t z ∧ Cuts.Join_d (S := S) D V p q r := by
  obtain ⟨φ,d⟩ := Upper_formula
  have good : ∀ U, Generic_d S B R B U → U x → ∀ Q' T' a' b',
      Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
      Qval_d S B R B U s a' → Qval_d S B R B U t b' →
      ∃ c', (J₀.extension U).mem c' Q' ∧ Upper (J₀.extension U) Q' T' a' b' c' := by
    intro U gen gx Q' T' a' b' vQ vT vs vt
    obtain ⟨w,X,L,hw,o⟩ := sacks U gen _ _ vQ vT
    exact tree_join (preserves_zfc_l J₀.start.order J₀.z gen) hw o (f.member gen gx vQ vs)
      (g.member gen gx vQ vt) (f.apart g ap gen gx vQ vT vs vt)
  obtain ⟨z,r,h,u⟩ := J₀.select _ d f.pre f.name g.name good
  exact ⟨z,r,h,u,J₀.join_of_holds f g h u⟩

theorem join (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell x t q)
    (ap : Apart_d (S := S) D V p q) :
    ∃ r, S.mem r D ∧ S.IsRestrictionOf I x r γ ∧ Cuts.Join_d (S := S) D V p q r := by
  obtain ⟨z,r,h,_,j⟩ := J₀.join_witness sacks f g ap
  exact ⟨r,h.row,h.cut,j⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
