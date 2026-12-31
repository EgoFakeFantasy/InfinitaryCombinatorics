import Formalizations.CHBracket.FactorLocal
import Formalizations.CHBracket.FactorTests

/-!
# Choosing both canonical children over an unchanged prefix

The first application of the maximum principle chooses the left
child together with the possibility of a right child. The second
applies to this particular name, so both choices work in every
generic through the original prefix.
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

def second : UnarySchema 3 where
  code := closedₛ treeCanonical_m (.bound 2) (.bound 1) .newest

include Z in
theoremₛ second_iff (η : Env S 3) (v : S.Domain) : second.denote η v ↔
    Canonical_d pairs (η.bound 1) (η.bound 0) v :=
  (second.denote_iff η v).trans (treeCanonical_sat_l pairs Z.1 (η.push v)
    (.bound 2) (.bound 1) .newest)

theorem ordered (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) :
    ∃ q r, J₀.Duo p q r := by
  let ρ := ((Definable.nilEnv B).push J₀.A).push s
  have names : ∀ j, Name_d S B (ρ.bound j) :=
    Fin.cases f.name (Fin.cases J₀.domain_name (fun i => Fin.elim0 i))
  have ok : ∀ U, Generic_d S B R B U → U x → ∀ η : Env (J₀.extension U) 2,
      (∀ j, Qval_d S B R B U (ρ.bound j) (η.bound j)) →
      ∃ y, (J₀.extension U).mem y (η.bound 1) ∧ initial.denote η y := by
    intro U gen gx η v
    obtain ⟨T',vT⟩ := name_value_l (R := R) (z := B) (U := U) J₀.name
    obtain ⟨w,X,L,hw,o⟩ := sacks U gen _ _ (v 1) vT
    obtain ⟨q,r,hq,hr,j⟩ := sides (ez gen) hw o (f.member gen gx (v 1) (v 0))
    exact ⟨q,hq,(initial_iff (ez gen) η q).mpr
      ⟨r,hr,(canonical_at (ez gen) hw ((o.cond _).mp (f.member gen gx (v 1) (v 0))).1).mpr j⟩⟩
  obtain ⟨t,q,g,h⟩ := J₀.witness initial ρ 1 rfl names f.pre ok
  have known : ∀ j, Name_d S B ((ρ.push t).bound j) := Fin.cases g.name names
  have ok' : ∀ U, Generic_d S B R B U → U x → ∀ η : Env (J₀.extension U) 3,
      (∀ j, Qval_d S B R B U ((ρ.push t).bound j) (η.bound j)) →
      ∃ y, (J₀.extension U).mem y (η.bound 2) ∧ second.denote η y := by
    intro U gen gx η v
    let θ : Env (J₀.extension U) 2 := ((Definable.nilEnv (η.bound 2)).push
      (η.bound 2)).push (η.bound 1)
    have val : ∀ j, Qval_d S B R B U (ρ.bound j) (θ.bound j) :=
      Fin.cases (v 1) (Fin.cases (v 2) (fun i => Fin.elim0 i))
    obtain ⟨r,hr,j⟩ := (initial_iff (ez gen) θ _).mp (h U gen gx θ val _ (v 0))
    exact ⟨r,hr,(second_iff (ez gen) η r).mpr j⟩
  obtain ⟨u,r,k,j⟩ := J₀.witness second (ρ.push t) 2 rfl known f.pre ok'
  refine ⟨q,r,(J₀.duo_iff f g k).mpr ?_⟩
  intro U gen gx a b c vs vt vu
  obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
  let η : Env (J₀.extension U) 3 := (((Definable.nilEnv Q').push Q').push a).push b
  have vals : ∀ i, Qval_d S B R B U ((ρ.push t).bound i) (η.bound i) :=
    Fin.cases vt (Fin.cases vs (Fin.cases vQ (fun i => Fin.elim0 i)))
  exact (second_iff (ez gen) η _).mp (j U gen gx η vals c vu)

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
