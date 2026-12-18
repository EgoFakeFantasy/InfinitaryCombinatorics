import SlalomIteration
import CheckedLaw

/-! Object-language preservation of the Laver property. The enumeration used in the proof disappears from the derived sentence. -/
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
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

noncomputable def outputSchema : BinarySchema 0 := {
  code := closedₛ captured_m (.bound 1) .newest }

noncomputable def inputSchema : BinarySchema 0 := {
  code := closedₛ tests_m (.bound 1) .newest }

def Ground (N : Structure.{u}) (C : N.Models ZFC) := Tests_d (pairing C)

theorem input (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η inputSchema.code.erase ↔ Ground N C (η.bound 1) (η.bound 0) :=
  tests_sat_l (pairing C) C.1 η (.bound 1) .newest

variable (θ : UnarySchema 2)

/-- Every row of every countable-support θ-history forces pointwise
capture by the old slaloms of all reals bounded by old finite alphabets. -/
noncomputable def forced : Sentence := CheckedLaw.between θ outputSchema true inputSchema

theoremₛ derives (spec : Definable.IsProper.{0} θ) (step : Step.{0} θ) :
    Derives ZFC (forced θ) := by
  apply CheckedLaw.derives_transfer θ outputSchema true inputSchema Property read Ground input
  intro N C enum onto w X b δ F K i D V G hw family it hd hv gen
  obtain ⟨rule,pr⟩ := rules C hw (Definable.factor C θ spec (Definable.nilEnv w))
  exact iteration C enum onto hw family rule pr it
    (fun _ _ _ _ _ _ succ hc hs hb hr _ g =>
      successor_row C spec.toOrdered step hw family it succ hc hs hb hr g) hd hv gen

theoremₛ preserves (proof : Derives ZFC (forced θ)) (hw : M.IsOmega ω)
    (family : Tests_d pairs ω X)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z Property ω X b D V U :=
  CheckedLaw.preserves_transfer Z θ outputSchema true inputSchema Property read Ground input
    proof hw family it hd hv gen

/-- A concrete factor need only supply the internal table argument.
The name of the real is arbitrary in the intermediate model. -/
theoremₛ step_of_tables (spec : Definable.Ordered.{u} θ)
    (data : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase →
      Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
      ∀ w a W, N.IsOmega w → Test_d (pairing C) w a W →
        Captures N w a W (η.bound 1) (η.bound 2)) :
    Step.{u} θ := by
  intro N C η sat
  obtain ⟨O,cap⟩ := data N C η sat
  refine ⟨O,?_⟩
  intro w G hw gen L ez e chk all inj X family
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have top := (spec.valid N C η sat).2
  have gb := gen.upward p _ gp top.1 (top.2 p (gen.proper p gp).1)
  exact captured_of_tables C hw O gen gb ez e chk all inj family (fun a W => cap w a W hw)

end Narrow

end InfinitaryCombinatorics.CountableSupport
