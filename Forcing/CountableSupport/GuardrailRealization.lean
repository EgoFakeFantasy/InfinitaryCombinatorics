import GuardrailOffer

/-! Turn a promise in every prefix extension into one order name forced to meet the extra specification. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
variable (M : Structure.{u}) (φ : UnarySchema 1) in
set_predicate Ensures_d / ensures_m (D V a N) in M using φ :=
  ⟪force_all_anchor_sat_l[⟨φ.code.erase,φ.code.closed⟩] (rowₛ[N,a],D,V,D)⟫

include Z in
theoremₛ ensures {φ : UnarySchema 1} (row : Row_stage_d M i D V b)
    (na : Name_d M D a) (nn : Name_d M D N)
    (top : Forces_d M D V D φ.code.erase (((Definable.nilEnv a).push a).push N) b) :
    Ensures_d M φ D V a N := by
  let η : Env M 2 := ((Definable.nilEnv a).push a).push N
  have terms : ∀ l : Term 2, Name_d M D (l.eval η) := by
    intro l
    cases l with
    | free _ => exact na
    | bound j => exact Fin.cases nn (Fin.cases na (fun i => Fin.elim0 i)) j
  intro p hp nz'
  have atp := (forces_regular_l row.order zf φ.code.erase η terms).1 b p row.base
    ⟨hp,nz',row.top p hp⟩ top
  exact (forces_env_l Z.1 _ φ.code.closed η _ (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) p).mp atp

theoremₛ realize_offer (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (hi : M.mem i δ) (ps : Plan_d M S) (seq : M.IsSequenceOfLength pairs S i) (term : Terminal_d pairs w b S i D V)
    (cp : Check_d M b P R) (ct : Check_d M b o t)
    (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R S, Pick_d M L h X R S → Requests_d pairs w D V X R S)
    {φ : UnarySchema 1} (na : Name_d M D a)
    (ok : Promised_d (M := M) φ D V b w P o Y A H W a) :
    ∃ x N, Install_d pairs w b t P H B S x ∧ Matrix.Triple_d M x R N t ∧
      Ensures_d M φ D V a N := by
  have instance' := term
  obtain_dep ⟨j,F,G,sj,it,hd,hv⟩ := instance'
  have row := it.1.stages i D V hd hv
  let ρ₀ := (Definable.nilEnv a).push a
  obtain_dep ⟨x,N,step,key,force⟩ := choose_stage Z enum onto hw fixed₀ hi seq term cp ct
    debts req φ ρ₀ (Fin.cases na (fun l => Fin.elim0 l)) (by
      intro Ω gen K₀ e chk _ _ ez F' avail ξ₀ val
      have gb := at_top row.order row.base row.top gen
      obtain_dep ⟨q,pre,top,cc,handles,extra⟩ := offer Z row.order gen gb e chk ez (val 0) ok F' avail
      refine ⟨q,pre,top,cc,handles,(UnarySchema.denote_iff φ ξ₀ q).mpr ?_⟩
      let ξ : Env K₀ 1 := ⟨Surface.sp_cons (ξ₀.bound 0) Fin.elim0,fun _ => ξ₀.bound 0⟩
      exact (Formula.closed_env_l φ.code.erase φ.code.closed (ρ := ξ.push q) (η := ξ₀.push q)
        (funext (Fin.cases rfl (Fin.cases rfl (fun l => Fin.elim0 l))))).mp
          ((UnarySchema.denote_iff φ ξ q).mp extra))
  refine ⟨x,N,step,key,?_⟩
  obtain_dep ⟨l,U,J,R',N',seq',term',tag,_,named,_⟩ := step
  obtain ⟨rfl,rfl,_⟩ := triple_unique key tag
  have eq := Z.1.eq_of_same_members i l fun s => (seq.2.2 s).trans (seq'.2.2 s).symm
  subst l
  obtain ⟨rfl,rfl⟩ := terminal_unique Z hw ps term term'
  exact ensures Z row na named.2.1 force

end Guardrail
end InfinitaryCombinatorics.CountableSupport
