import SlalomDifference
import SlalomSentence

/-! No real can hit every old real even once under the Laver property. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SetOfReals_d / setOfReals_m (w Y) in M using I :=
  ⟪∀ f, f ∈ Y ↔ Formula.satisfies_isFunctionFromTo_iff(f,w,w)⟫

noncomputable def allReals : BinarySchema 0 := {
  code := closedₛ setOfReals_m (.bound 1) .newest }

noncomputable def separationSchema : BinarySchema 0 := {
  code := closedₛ separate_m (.bound 1) .newest }

def All (N : Structure.{u}) (C : N.Models ZFC) (w Y : N.Domain) :=
  N.IsFunctionSpace (pairing C) Y w w

def Separated (N : Structure.{u}) (C : N.Models ZFC) := Separate_d (pairing C)

theorem all_read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η allReals.code.erase ↔ All N C (η.bound 1) (η.bound 0) :=
  setOfReals_sat_l (pairing C) C.1 η (.bound 1) .newest

theorem separation_read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η separationSchema.code.erase ↔ Separated N C (η.bound 1) (η.bound 0) :=
  separate_sat_l (pairing C) C.1 η (.bound 1) .newest

variable (θ₀ : UnarySchema 2)

/-- A uniform obstruction to Cohen genericity. For every real of a
stage there is a ground-model function differing at every coordinate. -/
noncomputable def separated : Sentence :=
  CheckedLaw.between θ₀ separationSchema true allReals

theoremₛ derives_separated (narrow : Derives ZFC (forced θ₀)) :
    Derives ZFC (separated θ₀) := by
  apply CheckedLaw.derives_transfer θ₀ separationSchema true allReals Separated separation_read All all_read
  intro N C _ _ w Y b δ F K i D V G hw old it hd hv gen
  obtain_dep ⟨X,family⟩ := tests C w
  have limited := preserves C θ₀ narrow hw family it hd hv gen
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order (ZFC.models_zf_l C) gen gb
  have ez := preserves_zfc_l row.order C gen
  have nat := image_omega_l (hEN := ez.1) e inj all (ZFC.models_zf_l C)
    (internal_foundation_l row.order (ZFC.models_zf_l C) gen) hw
    (fun A => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) A (e w))
  exact ⟨ez,e,chk,separate C hw ez e inj all nat old family
    ((checked_iff C row.base ez e chk).mp limited)⟩

theoremₛ preserves_separated (proof : Derives ZFC (separated θ₀)) {Ω : M.Domain → Prop}
    (hw : M.IsOmega w) (old : M.IsFunctionSpace pairs Y w w)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema θ₀))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D Ω) :
    Miller.CheckedAt Z Separated w Y b D V Ω :=
  CheckedLaw.preserves_transfer Z θ₀ separationSchema true allReals Separated separation_read All all_read
    proof hw old it hd hv gen

end Narrow

end InfinitaryCombinatorics.CountableSupport
