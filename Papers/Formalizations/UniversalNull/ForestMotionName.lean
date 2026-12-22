import Formalizations.UniversalNull.ReorderExtension
import Formalizations.UniversalNull.ForestNames
import Formalizations.UniversalNull.StationaryLift

/-! One name moves all finite-level conditions in every prefix extension, using only the ground trace of its key map. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (fp : Pieces_d pairs w P X N f)

section
variable (M : Structure.{u})
set_predicate ReorderTest_d / reorderTest_m (H u A T a c) bound in M :=
  ⟪Prefix.reorders_sat_l(a,c,A,T,u,H)⟫

set_predicate ForestMotion_d / forestMotion_m (w P v L d A T f H) in M :=
  ⟪name_sat_l(v,H) ∧ ∃ u a c, check_sat_l(d,f,u) ∧ check_sat_l(d,w,a) ∧ check_sat_l(d,P,c) ∧
    force_all_anchor_sat_l[⟨reorderTest_m,reorderTest_m_freeClosed⟩] (rowₛ[H,u,A,T,a,c],v,L,v)⟫
end

def reorderChoice : UnarySchema 5 := {code := closedₛ[reorderTest_m_freeClosed] reorderTest_m}

include hw py ord hd top names onto prodX hN fp in
theoremₛ forest_motion_name : ∃ H, ForestMotion_d M w P v L d A T f H := by
  obtain_dep ⟨u,cf,nu,_⟩ := zf_check_l M zf hd f
  obtain_dep ⟨a,cw,na,_⟩ := zf_check_l M zf hd w
  obtain_dep ⟨c,cp,nc,_⟩ := zf_check_l M zf hd P
  let ρ : Env M 5 := ⟨(Surface.sp_cons u (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons a (Surface.sp_cons c Fin.elim0))))),fun _ => v⟩
  have env : ∀ i, Name_d M v (ρ.bound i) :=
    (Fin.cases nu (Fin.cases names.1 (Fin.cases names.2.1 (Fin.cases na (Fin.cases nc (fun i => i.elim0))))))
  obtain_dep ⟨H,nh,_,pick⟩ := maximum_l ord Z reorderChoice ρ env
  refine ⟨H,nh,u,a,c,cf,cw,cp,?_⟩
  intro p hp nz
  have eq : (⟨Surface.sp_cons H ρ.bound,fun _ => v⟩ : Env M 6) = ρ.push H := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  have erase : reorderChoice.code.erase = reorderTest_m :=
    Definitional.ClosedFormula.erase_of_open reorderTest_m reorderTest_m_freeClosed
  rw [eq]
  change Forces_d M v L v reorderTest_m (ρ.push H) p
  rw [← erase]
  apply (pick p hp nz).mp
  apply forces_countable_l ord zf enum onto (.existsE reorderChoice.code.erase)
    reorderChoice.code.closed ρ env hp nz
  intro Γ bg gp ξ val
  have gd := bg.upward _ _ gp hd (top p hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf bg gd
  obtain_dep ⟨_,vt⟩ := name_value_l (R := L) (z := v) (U := Γ) names.2.2.1
  have ez := preserves_zfc_l ord Z bg
  obtain_dep ⟨_,_,_,_,_,_,power,_,_,_,_,sys,_⟩ :=
    forest_values Z ord hd names Γ bg gd e chk _ _ _ (val 1) (val 2) vt
  obtain_dep ⟨g,mv⟩ := reorder_in_extension Z hw py ez e inj full prodX hN fp power sys
  apply (Formula.satisfies_exists_iff _ _).mpr
  refine ⟨g,?_⟩
  rw [erase]
  apply (reorderTest_sat_l _ ez.1 (ξ.push g)).mpr
  change Reorders_d _ (ξ.bound 3) (ξ.bound 4) (ξ.bound 1) (ξ.bound 2) (ξ.bound 0) g
  have ew : ξ.bound 3 = e w := qval_unique_l (val 3) (chk _ _ cw)
  have ep : ξ.bound 4 = e P := qval_unique_l (val 4) (chk _ _ cp)
  have ef : ξ.bound 0 = e f := qval_unique_l (val 0) (chk _ _ cf)
  rw [ew,ep,ef]
  exact mv

include Z ord in
theoremₛ forest_motion_value (named : ForestMotion_d M w P v L d A T f H)
    {Γ : M.Domain → Prop} (bg : Generic_d M v L v Γ)
    (e : M.Domain → (At Γ).Domain) (chk : ∀ x r, Check_d M d x r → Qval_d M v L v Γ r (e x))
    {B' R' h : (At Γ).Domain} (va : Qval_d M v L v Γ A B') (vt : Qval_d M v L v Γ T R')
    (vh : Qval_d M v L v Γ H h) : Reorders_d (At Γ) (e w) (e P) B' R' (e f) h := by
  obtain_dep ⟨_,u,a,c,cf,cw,cp,force⟩ := named
  obtain_dep ⟨p,gp⟩ := bg.inhabited
  let ρ : Env M 6 := ⟨(Surface.sp_cons H (Surface.sp_cons u (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons a (Surface.sp_cons c Fin.elim0)))))),fun _ => v⟩
  let ξ : Env (At Γ) 6 := ⟨(Surface.sp_cons h (Surface.sp_cons (e f) (Surface.sp_cons B' (Surface.sp_cons R' (Surface.sp_cons (e w) (Surface.sp_cons (e P) Fin.elim0)))))),fun _ => h⟩
  have val : ∀ i, Qval_d M v L v Γ (ρ.bound i) (ξ.bound i) :=
    (Fin.cases vh (Fin.cases (chk _ _ cf) (Fin.cases va (Fin.cases vt (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cp) (fun i => i.elim0)))))))
  have ez := preserves_zfc_l ord Z bg
  exact (reorderTest_sat_l _ ez.1 ξ).mp ((forcing_closed_truth_l zf ord bg reorderTest_m
    reorderTest_m_freeClosed ρ ξ val).mp ⟨p,gp,force p (bg.proper _ gp).1 (bg.proper _ gp).2⟩)

include Z ord hd top names onto in
theoremₛ forest_motion_aut (named : ForestMotion_d M w P v L d A T f H) :
    FibreAut_d M v L A T H := by
  refine ⟨named.1,?_⟩
  intro p hp nz
  let ρ : Env M 3 := ⟨(Surface.sp_cons H (Surface.sp_cons T (Surface.sp_cons A Fin.elim0))),fun _ => v⟩
  have env : ∀ i, Name_d M v (ρ.bound i) :=
    Fin.cases named.1 (Fin.cases names.2.1 (Fin.cases names.1 (fun i => Fin.elim0 i)))
  apply forces_countable_l ord zf enum onto (aut_m (.bound 2) (.bound 1) (.bound 2) .newest)
    (aut_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ env hp nz
  intro Γ bg gp ξ val
  obtain_dep ⟨e,chk,_⟩ := check_map_l ord zf bg (bg.upward _ _ gp hd (top p hp))
  exact (aut_sat_l (preserves_zfc_l ord Z bg).1 ξ (.bound 2) (.bound 1) (.bound 2) .newest).mpr
    (forest_motion_value Z ord named bg e chk (val 2) (val 1) (val 0)).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
