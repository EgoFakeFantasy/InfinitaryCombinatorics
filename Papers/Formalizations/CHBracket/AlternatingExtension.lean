import Formalizations.CHBracket.AlternatingDerivation
import FreshRows
import BinaryReal
import FactorAt

/-!
# Ground maps and the first uncountable in each extension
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

variable {i B R : S.Domain} {U : S.Domain → Prop}

abbrev ext (B R : S.Domain) (U : S.Domain → Prop) :=
  extension_l S (ZFC.models_zf_l P.z) B R B U

structure Ground (B R : S.Domain) (U : S.Domain → Prop)
    (e : S.Domain → (P.ext B R U).Domain) : Prop where
  zfc : (P.ext B R U).Models ZFC
  checks : ∀ a s, Check_d S P.b a s → Qval_d S B R B U s (e a)
  full : ∀ a y, y ∈ e a ↔ ∃ c, S.mem c a ∧ e c = y
  inj : Function.Injective e
  nat : (P.ext B R U).IsOmega (e P.ω)
  first : (P.ext B R U).IsHartogsNumber (pairing zfc) (e P.X) (e P.ω)

theorem base (h : P.Row i B R) (g : Generic_d S B R B U) : U P.b := by
  have st := (P.stable h).1
  obtain ⟨p,hp⟩ := g.inhabited
  exact g.upward p P.b hp st.base (st.top p (g.proper p hp).1)

theorem ground (h : P.Row i B R) (g : Generic_d S B R B U) : ∃ e, P.Ground B R U e := by
  obtain ⟨st,pr⟩ := P.stable h
  have gb := P.base h g
  have z := ZFC.models_zf_l P.z
  have ez := preserves_zfc_l st.order P.z g
  obtain ⟨e,check,full,inj⟩ := check_map_l st.order z g gb
  have nat := image_omega_l (hEN := ez.1) e inj full z
    (internal_foundation_l st.order z g) P.hw
    (fun T => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) T (e P.ω))
  exact ⟨e,ez,check,full,inj,nat,proper_omega_one_l st.order P.z g P.hw pr gb e inj full check P.one⟩

theorem generic (h : P.Row i B R) (f : ℕ → S.Domain) (onto : Function.Surjective f) :
    ∃ U e, Generic_d S B R B U ∧ P.Ground B R U e := by
  have st := (P.stable h).1
  obtain ⟨g,gen,_⟩ := internal_generic_l st.order f onto st.base
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) B (eq ▸ st.base))
  obtain ⟨e,a⟩ := P.ground h gen
  exact ⟨g,e,gen,a⟩

variable {D V : S.Domain}

theorem commute (h : P.Row i B R)
    {j} (pre : PrefixMap P.z B R D V U j)
    {e} (fin : P.Ground D V U e)
    {a} (beg : P.Ground B R (fun p => S.mem p B ∧ U p) a) (x : S.Domain) :
    j (a x) = e x := by
  obtain ⟨s,c,_,_⟩ := zf_check_l S (ZFC.models_zf_l P.z) (P.stable h).1.base x
  exact qval_unique_l (pre.names _ _ (beg.checks x s c)) (fin.checks x s c)

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
