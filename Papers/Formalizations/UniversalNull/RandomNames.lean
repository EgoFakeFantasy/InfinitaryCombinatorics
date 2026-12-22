import Formalizations.UniversalNull.RandomFactor
import YesMetaZFC.Model.Forcing.TwoStep.CCC.Preservation
import YesMetaZFC.Model.Forcing.TwoStep.Presentation
import YesMetaZFC.Model.Forcing.TwoStep.Embedding

/-! Canonical names for the full second step over an arbitrary
preorder. No row coding is required of first-stage conditions. -/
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

include Z in
private theorem transfer_valid {m : Nat} {φ χ : Formula 1 m} {ρ : Env M m}
    (ord : Cond_order_d M B R B) (hb : M.mem b B)
    (closed : φ.FreeClosed) (closed' : χ.FreeClosed)
    (valid : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N m,
      Formula.satisfies η φ → Formula.satisfies η χ)
    (names : ∀ v : Term m, Name_d M B (v.eval ρ)) (forced : Forces_d M B R B φ ρ b) :
    Forces_d M B R B χ ρ b := by
  have ne : b ≠ B := fun e => KP.mem_irrefl_d kp B (e ▸ hb)
  have imp : (Definitional.Formula.imp φ χ).FreeClosed := by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨closed,closed'⟩
  apply forces_mp_l Z.1 (forces_regular_l ord zf φ ρ names).1
    (forces_regular_l ord zf χ ρ names) hb ne _ forced
  exact forces_valid_l ord Z _ imp (fun N z η => (Formula.satisfies_imp_iff _ _ _).mpr
    (valid N z η)) ρ (fun i => names (.bound i)) hb ne

open Definable in
theoremₛ random_names (ord : Cond_order_d M B R B) (hb : M.mem b B) :
    ∃ A T t, Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      Norm_name_d M pairs B R B A A ∧ Norm_name_d M pairs B R B T T ∧ Norm_name_d M pairs B R B t t ∧
      (∀ p, M.mem p B → p ≠ B → Forces_d M B R B factor.code.erase
        ((((nilEnv B).push T).push A).push t) p) ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (ccc_exists_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b := by
  obtain_dep ⟨A,T,t,raw,_⟩ := canonical Z factor presentation.toDescription.defines (nilEnv B) ord b
  obtain_dep ⟨nt,na,nh,xt,xa,xh,_,fa,fh⟩ := (decode Z factor (nilEnv B) B R b A T t).mp raw
  have ne : b ≠ B := fun e => KP.mem_irrefl_d kp B (e ▸ hb)
  have names : ∀ v : Term 2, Name_d M B (v.eval (ord_env_l M A T)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound i => exact Fin.cases na (fun _ => nt) i
  have names' : ∀ v : Term 3, Name_d M B (v.eval (top_env_l A T t)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound i => exact Fin.cases nh (fun j => names (.bound j)) i
  have hc := (forces_env_l (B := B) (R := R) (z := B) Z.1
    (carrier factor).code.erase (carrier factor).code.closed (((nilEnv B).push T).push A)
    (ord_env_l M A T) (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) b).mp (fa b hb ne)
  have full := (forces_env_l (B := B) (R := R) (z := B) Z.1 factor.code.erase factor.code.closed
    ((((nilEnv B).push T).push A).push t) (top_env_l A T t)
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) b).mp (fh b hb ne)
  refine ⟨A,T,t,na,nt,nh,xa,xt,xh,fh,?_,?_,?_⟩
  · refine transfer_valid Z ord hb (carrier factor).code.closed (preord_m_freeClosed _ _ rfl rfl)
      ?_ names hc
    intro N z η h
    obtain_dep ⟨x,hx⟩ := (Formula.satisfies_exists_iff η factor.code.erase).mp h
    exact (preord_sat_l z.1 η .newest (.bound 1)).mpr (presentation.valid N z (η.push x) hx).1
  · refine transfer_valid Z ord hb (carrier factor).code.closed (ccc_exists_m_freeClosed _ _ rfl rfl)
      ?_ names hc
    intro N z η h
    obtain_dep ⟨x,hx⟩ := (Formula.satisfies_exists_iff η factor.code.erase).mp h
    obtain_dep ⟨w,hw,full,_⟩ := (read_factor z (η.push x)).mp hx
    let K := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
    exact (ccc_exists_sat_l K z.1 η .newest (.bound 1)).mpr ⟨w,hw,full.2.2.2.1⟩
  exact transfer_valid Z ord hb factor.code.closed (top_m_freeClosed _ _ _ rfl rfl rfl)
    (fun N z η h => (top_sat_l z.1 η (.bound 1) (.bound 2) .newest).mpr
      (presentation.valid N z η h).2.1) names' full

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
