import CantorNet
import OldReals
import SlalomSentence

/-! The Laver property bounds the size of a cover by closed null sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

noncomputable def atlasSchema : BinarySchema 0 := {
  code := closedₛ atlas_m (.bound 1) .newest }

noncomputable def netSchema : BinarySchema 0 := {
  code := closedₛ net_m (.bound 1) .newest }

def Tables (N : Structure.{u}) (C : N.Models ZFC) := Atlas_d (pairing C)
def Covering (N : Structure.{u}) (C : N.Models ZFC) := Net_d (pairing C)

theorem atlas_read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η atlasSchema.code.erase ↔ Tables N C (η.bound 1) (η.bound 0) :=
  atlas_sat_l (pairing C) C.1 η (.bound 1) .newest

theorem net_read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η netSchema.code.erase ↔ Covering N C (η.bound 1) (η.bound 0) :=
  net_sat_l (pairing C) C.1 η (.bound 1) .newest

variable (θ₀ : UnarySchema 2)

/-- For every stage, all reals are paths through old thin tables.
There is no cardinal arithmetic assumption in this statement. -/
noncomputable def oldTables : Sentence :=
  CheckedLaw.between θ₀ netSchema true atlasSchema

theoremₛ derives_null (narrow : Derives ZFC (Narrow.forced θ₀)) :
    Derives ZFC (oldTables θ₀) := by
  apply CheckedLaw.derives_transfer θ₀ netSchema true atlasSchema Covering net_read Tables atlas_read
  intro N C _ _ w Y b δ F K i D V G hw old it hd hv gen
  obtain_dep ⟨X,family⟩ := Narrow.tests C w
  have limited := Narrow.preserves C θ₀ narrow hw family it hd hv gen
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order (ZFC.models_zf_l C) gen gb
  have ez := preserves_zfc_l row.order C gen
  have nat := image_omega_l (hEN := ez.1) e inj all (ZFC.models_zf_l C)
    (internal_foundation_l row.order (ZFC.models_zf_l C) gen) hw
    (fun A => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) A (e w))
  exact ⟨ez,e,chk,net_of_capture C ez e inj all hw nat old family
    ((Narrow.checked_iff C row.base ez e chk).mp limited)⟩

variable (J : kpair_convention_l.Interpretation M) in
set_predicate CompactOne_d / compactOne_m () bound in M using J :=
  ⟪∃ w k P, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ cov_sat_l(w,P,k) ∧
    ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ compactCover_sat_l(w,P,A)⟫

noncomputable def compactOne : Sentence := ⟨compactOne_m,compactOne_m_freeClosed⟩

theoremₛ small_cover (spec : Definable.IsProper.{u} θ₀)
    (keep : Derives ZFC (Narrow.forced θ₀)) :
    Definable.Result.{u} θ₀ compactOne true := by
  apply Definable.old_family θ₀ spec Covering Tables
  · intro G z w a c P ch
    obtain ⟨hw,_,_,power,cont⟩ := ch
    obtain_dep ⟨Y,stock,size⟩ := atlas z hw power cont
    exact ⟨Y,size,stock⟩
  · intro G z _ _ w Y b δ F K i D V U hw old it hd hv gen
    exact CheckedLaw.preserves_transfer z θ₀ netSchema true atlasSchema Covering net_read
      Tables atlas_read (derives_null θ₀ keep) hw old it hd hv gen
  intro N z w k Y hw one size net η
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtain_dep ⟨A,cap,cov⟩ := compact_cover z hw power one.1 size net
  exact (compactOne_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,P,hw,one,power,cover_one z hw power one cap cov.1,A,cap,cov⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
