import Formalizations.CHBracket.SequenceStable
import Formalizations.CHBracket.FactorChoice

/-!
# Simultaneous choice of a lower bound over the earlier part

The Sacks case imposes a literal intersection in addition to the
order bound. For a closed factor only the order bound is needed.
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
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z
variable {Q₀ T₀ F₀ : (J₀.extension U₀).Domain}
variable {gen : Generic_d S B R B U₀}

set_predicate Bounded_d / rowSequenceBound_m (A T F G p) in S :=
  ⟪p ∈ A ∧ Formula.satisfies_extensionalEq_iff_eq(F,G) ∧
    ∀ i s, entry_sat_l(i,s,F) → entry_sat_l(p,s,T)⟫

set_predicate Intersection_d / rowSequenceInter_m (A T F G p) in S :=
  ⟪rowSequenceBound_sat_l(A,T,F,G,p) ∧
    (∀ x, x ∈ p ↔ ∀ i s, entry_sat_l(i,s,F) → x ∈ s)⟫

abbrev Bounded : Relation := fun M => Bounded_d (S := M)

theorem Bounded_formula : ∃ φ, Defines φ Bounded := by
  let φ : UnarySchema 4 := {
    code := closedₛ rowSequenceBound_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  refine ⟨φ,?_⟩
  intro M h η v
  exact (φ.denote_iff η v).trans (rowSequenceBound_sat_l h (η.push v) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)

abbrev Intersection : Relation := fun M => Intersection_d (S := M)

theorem Intersection_formula : ∃ φ, Defines φ Intersection := by
  let φ : UnarySchema 4 := {
    code := closedₛ rowSequenceInter_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  refine ⟨φ,?_⟩
  intro M h η v
  exact (φ.denote_iff η v).trans (rowSequenceInter_sat_l h (η.push v) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)

theorem simultaneous {φ : UnarySchema 4} {R₀ : Relation} (defn : Defines φ R₀)
    (l : J₀.BelowRows w F y)
    (lower : ∀ (M : Structure.{1}) (A T F p : M.Domain), R₀ M A T F F p →
      Bounded_d (S := M) A T F F p)
    (valid : ∀ U, ∀ gen : Generic_d S B R B U, U y →
      ∀ Q' T' F₀ : (J₀.extension U).Domain,
        Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' → J₀.Read F gen F₀ →
        ∃ p, (J₀.extension U).mem p Q' ∧ R₀ (J₀.extension U) Q' T' F₀ F₀ p) :
    ∃ u r, J₀.Cell y u r ∧ (∀ i p, Entry_d S i p F → Entry_d S r p V) ∧
      ∀ U, ∀ gen : Generic_d S B R B U, U y →
        ∀ Q' T' a : (J₀.extension U).Domain, Qval_d S B R B U J₀.A Q' →
          Qval_d S B R B U J₀.T T' → Qval_d S B R B U u a →
          ∃ F₀, J₀.Read F gen F₀ ∧ R₀ (J₀.extension U) Q' T' F₀ F₀ a := by
  obtain ⟨t,nt,v⟩ := J₀.name_of_rows l.fn
  obtain ⟨u,r,g,d⟩ := J₀.select _ defn l.pre nt nt (by
    intro U gen gy Q' T' a b vQ vT va vb
    obtain rfl := qval_unique_l va vb
    exact valid U gen gy _ _ _ vQ vT (v _ gen _ va))
  refine ⟨u,r,g,?_,?_⟩
  · intro i p ip
    obtain ⟨x,s,f⟩ := J₀.read (l.fn.output_mem_of_pairMember ip)
    apply g.test f (l.below _ _ _ _ ip f)
    intro U gen gy T' a b vT vu vs
    obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
    obtain ⟨F₀,vt⟩ := name_value_l (R := R) (z := B) (U := U) nt
    exact (lower _ _ _ _ _ (d U gen gy _ _ _ _ _ vQ vT vt vt vu)).2.2 _ _
      ((v U gen _ vt).at_index ip f vs)
  intro U gen gy Q' T' a vQ vT vu
  obtain ⟨F₀,vt⟩ := name_value_l (R := R) (z := B) (U := U) nt
  exact ⟨F₀,v _ gen _ vt,d U gen gy _ _ _ _ _ vQ vT vt vt vu⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
