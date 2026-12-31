import SlalomSacks
import BinarySlaloms
import FrechetPreservation

/-! Sacks property for arbitrary ordinal iterations, in the original deduction kernel. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {a u v X A Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

noncomputable def stockSchema : BinarySchema 0 := {
  code := closedₛ stock_m (.bound 1) .newest }

noncomputable def traceSchema : BinarySchema 0 := {
  code := closedₛ traces_m (.bound 1) .newest }

def Supply (N : Structure.{u}) (C : N.Models ZFC) := Stock_d (pairing C)
def Tracing (N : Structure.{u}) (C : N.Models ZFC) := Traces_d (pairing C)

theorem stock_read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η stockSchema.code.erase ↔ Supply N C (η.bound 1) (η.bound 0) :=
  stock_sat_l (pairing C) C.1 η (.bound 1) .newest

theorem trace_read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η traceSchema.code.erase ↔ Tracing N C (η.bound 1) (η.bound 0) :=
  traces_sat_l (pairing C) C.1 η (.bound 1) .newest

variable (θ : UnarySchema 2)

/-- Every new real, with no old bound given, is pointwise contained
in some ground slalom of the prescribed width. -/
noncomputable def sacks : Sentence := CheckedLaw.between θ traceSchema true stockSchema

theoremₛ derives_sacks (bound : Derives ZFC (Bounding.forced θ))
    (narrow : Derives ZFC (forced θ)) : Derives ZFC (sacks θ) := by
  apply CheckedLaw.derives_transfer θ traceSchema true stockSchema Tracing trace_read Supply stock_read
  intro N C _ _ w Y b δ F K i D V G hw stock it hd hv gen
  obtain_dep ⟨W,space⟩ := ZF.exists_functionSpace (ZFC.models_zf_l C) (pairing C) w w
  obtain_dep ⟨X,family⟩ := tests C w
  have old := Bounding.preserves C θ bound hw (Bounding.full C hw space) it hd hv gen
  have limited := preserves C θ narrow hw family it hd hv gen
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order (ZFC.models_zf_l C) gen gb
  have ez := preserves_zfc_l row.order C gen
  exact ⟨ez,e,chk,traces C ez e inj all space family stock
    ((Bounding.checked_iff C row.base ez e chk).mp old)
    ((checked_iff C row.base ez e chk).mp limited)⟩

theoremₛ preserves_sacks (proof : Derives ZFC (sacks θ))
    {δ F K : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (stock : Stock_d pairs ω Y)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z Tracing ω Y b D V U :=
  CheckedLaw.preserves_transfer Z θ traceSchema true stockSchema Tracing trace_read Supply stock_read
    proof hw stock it hd hv gen

end Narrow


theoremₛ Sacks.derives_sacks_iteration : Derives ZFC (Narrow.sacks Sacks.formula) :=
  Narrow.derives_sacks _ Sacks.derives_bounding_iteration Sacks.derives_laver_iteration

theoremₛ Silver.derives_sacks_iteration : Derives ZFC (Narrow.sacks Silver.formula) :=
  Narrow.derives_sacks _ Silver.derives_bounding_iteration Silver.derives_laver_iteration

end InfinitaryCombinatorics.CountableSupport
