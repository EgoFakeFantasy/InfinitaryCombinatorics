import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import Formalizations.CHBracket.TreeSentences
import Formalizations.CHBracket.FactorCell

/-!
# Internal tests for preservation at a successor coordinate

The prefix used for a preservation test is that of the stronger row.
For a canonical pair, all three rows have the same prefix. Each test
is a single first-order formula in the original model.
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

variable (φ : UnarySchema 2) in
set_predicate Forced_d / gradeForced_m (B R x s t u) in S :=
  ⟪force_closed_read_l[⟨φ.code.erase, φ.code.closed⟩] (rowₛ[u,t,s], B, R, B, x, B)⟫

set_predicate Duo_d / gradeDuo_m (γ B R D h p q r) in S :=
  ⟪p ∈ D ∧ q ∈ D ∧ r ∈ D ∧ ∃ x ∈ B, ∃ s t u, row_append_sat_l(γ,h,x,s,p) ∧
    row_append_sat_l(γ,h,x,t,q) ∧ row_append_sat_l(γ,h,x,u,r) ∧
    gradeForced_sat_l[canonical] (B,R,x,s,t,u)⟫

set_predicate Guard_d / gradeGuard_m (γ B R D V b h m p q) in S :=
  ⟪p ∈ D ∧ q ∈ D ∧ entry_sat_l(q,p,V) ∧ ∃ x ∈ B, ∃ y ∈ B, ∃ s t u,
    row_append_sat_l(γ,h,x,s,p) ∧ row_append_sat_l(γ,h,y,t,q) ∧ check_sat_l(b,m,u) ∧
    gradeForced_sat_l[retain] (B,R,y,u,s,t)⟫

abbrev Duo (p q r) := Duo_d (S := S) γ B R D J₀.t p q r
abbrev Guard (m p q) := Guard_d (S := S) γ B R D V J₀.b J₀.t m p q

theorem Cell.unique {J₀ : Transition S γ B R D V} (f : J₀.Cell x s p)
    (g : J₀.Cell y t p) : x = y ∧ s = t :=
  row_append_injective_l J₀.z.1 (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l J₀.z)) γ)
    (J₀.start.rows _ f.pre) (J₀.start.rows _ g.pre) f.app g.app

include J₀ in
theorem force_iff (φ : UnarySchema 2) (hx : S.mem x B)
    (hs : Name_d S B s) (ht : Name_d S B t) (hu : Name_d S B u) :
    Forced_d (S := S) φ B R x s t u ↔
      ∀ U, Generic_d S B R B U → U x → ∀ a b c : (J₀.extension U).Domain, Qval_d S B R B U s a →
        Qval_d S B R B U t b → Qval_d S B R B U u c →
          φ.denote (((Definable.nilEnv a).push a).push b) c := by
  let ρ : Env S 3 := ⟨Surface.sp_cons u (Surface.sp_cons t (Surface.sp_cons s Fin.elim0)),fun _ => B⟩
  have names : ∀ i, Name_d S B (ρ.bound i) :=
    Fin.cases hu (Fin.cases ht (Fin.cases hs (fun i => Fin.elim0 i)))
  change Forces_d S B R B φ.code.erase ρ x ↔ _
  constructor
  · intro d U gen gx a b c va vb vc
    let η : Env (J₀.extension U) 2 := ((Definable.nilEnv a).push a).push b
    have vals : ∀ i, Qval_d S B R B U (ρ.bound i) ((η.push c).bound i) :=
      Fin.cases vc (Fin.cases vb (Fin.cases va (fun i => Fin.elim0 i)))
    exact (φ.denote_iff η c).mpr ((forcing_closed_truth_l baseZF J₀.start.order gen
      φ.code.erase φ.code.closed ρ (η.push c) vals).mp ⟨x,gx,d⟩)
  obtain ⟨e,onto⟩ := J₀.count
  intro d
  apply forces_countable_l J₀.start.order baseZF e onto φ.code.erase φ.code.closed
    ρ names hx (J₀.nonzero hx)
  intro U gen gx η v
  have h := (φ.denote_iff _ _).mp (d _ gen gx _ _ _ (v 2) (v 1) (v 0))
  refine (Formula.closed_env_l _ φ.code.closed ?_).mp h
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
