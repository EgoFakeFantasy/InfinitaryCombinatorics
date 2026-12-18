import SubmatrixWitness

/-! Definability of a row reading at Boolean value one. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
include Z in
theoremₛ force_of (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) {ψ : BinarySchema 1}
    (na : Name_d M D a) (nx : Name_d M D x) (ny : Name_d M D y)
    (solve : ∀ H, Generic_d M D V D H →
      let K := extension_l M zf D V D H
      ∀ c u v, Qval_d M D V D H a c → Qval_d M D V D H x u → Qval_d M D V D H y v →
        FormulaAt_d K ψ c u v) :
    Forced_d M ψ D V a x y := by
  apply (read_forced Z).mpr
  intro p hp
  apply forces_countable_l O zf enum surj ψ.code.erase ψ.code.closed (env a x y a)
    (Fin.cases ny (Fin.cases nx (Fin.cases na (fun i => Fin.elim0 i)))) hp (nz Z hp)
  intro H gen gp ξ val
  let η : Env (extension_l M zf D V D H) 1 := ⟨Surface.sp_cons (ξ.bound 2) Fin.elim0,
    fun _ => ξ.bound 2⟩
  have eq : ξ.bound = ((η.push (ξ.bound 1)).push (ξ.bound 0)).bound :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  apply (YesMetaZFC.SetTheory.Definitional.ClosedFormula.denote_iff ψ.code ξ).mp
  rw [eq]
  exact solve H gen _ _ _ (val 2) (val 1) (val 0)

noncomputable def rowCode : BinarySchema 1 :=
  { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }

theoremₛ rowCode_iff (hE : Extensional M) :
    FormulaAt_d M rowCode F i y ↔ ent i y F := by
  let η : Env M 1 := ⟨Surface.sp_cons F Fin.elim0,fun _ => F⟩
  exact (BinarySchema.denote_iff rowCode η i y).trans
    (entry_sat_l M hE ((η.push i).push y) (.bound 1) .newest (.bound 2))

variable (M : Structure.{u}) in
set_predicate Recorded_d / recorded_m (b D V t i s) in M :=
  ⟪∃ j, check_sat_l(b,i,j) ∧ Forced_d[rowCode] (D,V,t,j,s)⟫

theoremₛ recorded_entry (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (record : Recorded_d M b D V t i s)
    {F y : (large).Domain} (vf : Qval_d M D V D Ω t F) (vy : Qval_d M D V D Ω s y) :
    Entry_d (large) (e i) y F := by
  obtain_dep ⟨j,cj,force⟩ := record
  exact (rowCode_iff (preserves_zfc_l O Z gen).1).mp (holds Z O gen force vf (chk i j cj) vy)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
