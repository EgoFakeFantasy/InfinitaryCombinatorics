import Formalizations.UniversalNull.DiagonalRealization

/-! One normalized first-stage name for the pullback on the new random
order. Its defining graph is forced over every first condition. -/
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

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B
variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)

variable (M : Structure.{u}) in
set_predicate NamedSpatial_d / namedSpatial_m (B R A T u H) in M :=
  ⟪name_sat_l(B,u) ∧ name_sat_l(B,H) ∧
    force_all_anchor_sat_l[⟨realization.code.erase,realization.code.closed⟩] (rowₛ[H,u,T,A],B,R,B)⟫

include ord enum onto top names in
theoremₛ spatial_name (hw : M.IsOmega w) (py : pow P w) (a : Admissible_d pairs w P f g)
    (hb : M.mem b B) :
    ∃ u H, Check_d M b f u ∧ Norm_name_d M pairs B R B H H ∧ NamedSpatial_d M B R A T u H := by
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf hb f
  let ρ : Env M 3 := ⟨Surface.sp_cons u (Surface.sp_cons T (Surface.sp_cons A Fin.elim0)),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nu
    (Fin.cases names.2.1 (Fin.cases names.1 (fun i => Fin.elim0 i)))
  obtain_dep ⟨H,nh,norm,pick⟩ := maximum_l ord Z realization ρ env
  refine ⟨u,H,cu,norm,nu,nh,?_⟩
  intro p hp ne
  have eq : (⟨Surface.sp_cons H ρ.bound,fun _ => B⟩ : Env M 4) = ρ.push H := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [eq]
  apply (pick p hp ne).mp
  apply forces_countable_l ord zf enum onto (.existsE realization.code.erase)
    realization.code.closed ρ env hp ne
  intro Ω gen gp ξ val
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf gen (gen.upward p b gp hb (top p hp))
  obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have fact := read_random Z ord names gen hp gp (val 2) (val 1) vt
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨h,act⟩ := realize Z ez ι inj full hw py a fact
  apply (Formula.satisfies_exists_iff _ _).mpr
  refine ⟨h,(read_realization ez (ξ.push h)).mpr ?_⟩
  change Realizes_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0) h
  have ef : ξ.bound 0 = ι f := qval_unique_l (val 0) (chk f u cu)
  rw [ef]
  exact act

include Z ord in
theoremₛ spatial_value (named : NamedSpatial_d M B R A T u H)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    {a l f' h : (Ext Ω).Domain} (va : Qval_d M B R B Ω A a)
    (vt : Qval_d M B R B Ω T l) (vu : Qval_d M B R B Ω u f') (vh : Qval_d M B R B Ω H h) :
    Realizes_d (pairing (preserves_zfc_l ord Z gen)) a l f' h := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  let ρ : Env M 4 := ⟨Surface.sp_cons H (Surface.sp_cons u (Surface.sp_cons T
    (Surface.sp_cons A Fin.elim0))),fun _ => B⟩
  let η : Env (Ext Ω) 4 := ⟨Surface.sp_cons h (Surface.sp_cons f' (Surface.sp_cons l
    (Surface.sp_cons a Fin.elim0))),fun _ => h⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vh (Fin.cases vu (Fin.cases vt (Fin.cases va (fun i => Fin.elim0 i))))
  exact (read_realization (preserves_zfc_l ord Z gen) η).mp
    ((forcing_closed_truth_l zf ord gen realization.code.erase realization.code.closed
      ρ η vals).mp ⟨p,gp,named.2.2 p (gen.proper p gp).1 (gen.proper p gp).2⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
