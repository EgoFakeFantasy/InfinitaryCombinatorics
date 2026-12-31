import Formalizations.CHBracket.RowReadCode
import Formalizations.CHBracket.RowPreservation

/-!
# The continuum in the alternating extension

Use choice in the quotient to select one code for every real.
The code can be read using just the terminal generic, without
recovering the prefix that supplied it.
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

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U

variable (lt : Inaccessible_d (pairing P.z) κ) (h : P.Row κ D V)
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
include lt h gen m

theorem upper (few : P.ShortRows κ) {Q} (power : (late).IsPowerSetOf Q (e P.ω)) :
    (late).CardinalLessOrEqual (pairing m.zfc) Q (e κ) := by
  have z := ZFC.models_zf_l P.z
  have ez := ZFC.models_zf_l m.zfc
  obtain ⟨C,⟨r,size⟩,stock⟩ := P.real_codes lt h few
  obtain ⟨τ,name⟩ := gname_exists_l z (P.stable h).1.base
  obtain ⟨G,gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l z (P.stable h).1.order gen name gv e m.checks
  let ρ := ((Definable.nilEnv G).push (e P.ω)).push G
  let φ : BinarySchema 2 := {
    code := closedₛ decode_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X t : φ.denote ρ X t ↔ Decode_d (S := late) (e P.ω) G X t :=
    readₛ decode_sat_l m.zfc.1 ((ρ.push X).push t) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨J,fn,law⟩ := ZFC.uniformize_formula_l (pairing m.zfc) m.zfc φ ρ (X := Q) (Y := e C) (by
    intro X hX
    obtain ⟨t,u,d⟩ := P.decode_real lt h gen m stock filter ((power X).mp hX)
    exact ⟨e t,(m.full C _).mpr ⟨t,u,rfl⟩,(read X _).mpr d⟩)
  have inj : (late).IsSetInjectionFromTo (pairing m.zfc) J Q (e C) := by
    refine ⟨fn,fun X Y t x y => m.zfc.1.eq_of_same_members X Y (fun a => ?_)⟩
    have rx := (read X t).mp (law X t x)
    have ry := (read Y t).mp (law Y t y)
    by_cases i : (late).mem a (e P.ω)
    · exact (rx a i).trans (ry a i).symm
    have sx := (power X).mp (fn.input_mem_of_pairMember x)
    have sy := (power Y).mp (fn.input_mem_of_pairMember y)
    exact ⟨fun u => (i (sx a u)).elim,fun v => (i (sy a v)).elim⟩
  exact ZF.exists_compositionInjection ez (pairing m.zfc) inj
    (image_injection_l e m.inj m.full size)

theorem values (count : CountableModels.SetForcing.Enumerated S) :
    (late).IsHartogsNumber (pairing m.zfc) (e P.X) (e P.ω) ∧
    (late).IsHartogsNumber (pairing m.zfc) (e κ) (e P.X) ∧
    (late).IsRegularCardinal (pairing m.zfc) (e κ) ∧
    ∀ Q, (late).IsPowerSetOf Q (e P.ω) → (late).IsCardinalOf (pairing m.zfc) (e κ) Q := by
  obtain ⟨reg,two⟩ := P.omega_two lt h gen m count
  refine ⟨m.first,two,reg,fun Q q => ?_⟩
  exact P.continuum h gen m lt.2.1 (P.omega_lt lt) reg.1 reg q
    (P.upper lt h gen m (P.short_rows count lt) q)

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
