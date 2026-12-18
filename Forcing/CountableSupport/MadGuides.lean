import MadSharedTheory
import CheckedLaw

/-! Preservation of ideal tightness by countable support iterations with trace guides. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad
open RowQuotient Miller Values
variable {w κ A b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
variable (θ : UnarySchema 2)

noncomputable def hitSchema : BinarySchema 0 :=
  {code := closedₛ oneHit_m (.bound 1) .newest}

noncomputable def keepsHit : Sentence := CheckedLaw.atStages θ hitSchema true

noncomputable def tightSchema : BinarySchema 0 :=
  {code := closedₛ tightMad_m (.bound 1) .newest}

noncomputable def keepsTight : Sentence := CheckedLaw.atStages θ tightSchema true

/-- Preserve the diagonalization property without requiring that the
old family be almost disjoint. This allows applying the result to its
entire ideal. -/
theoremₛ derives_hit (spec : Definable.Ordered.{0} θ) (proper : Definable.IsProper.{0} θ)
    (guide : Guides.{0} θ) : Derives ZFC (keepsHit θ) := by
  apply CheckedLaw.derives_support θ hitSchema true (fun _ z => OneHit_d (pairing z))
    (fun _ z η => oneHit_sat_l (pairing z) z.1 η (.bound 1) .newest)
  intro G z enum onto w X b δ F K i D V U hw fam it hd hv gen
  exact one_hit_all_for z spec proper guide enum onto hw it fam hd hv gen

/-- Each new sequence of positive sets is met by the checked image of
an old ideal member. The checked family itself remains tight MAD. -/
theoremₛ tight_of_hit (proof : Derives ZFC (keepsHit θ))
    (hw : M.IsOmega w) (fam : TightMad_d pairs w A)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ z => TightMad_d (pairing z)) w A b D V U := by
  have row := it.1.stages γ D V hd hv
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen
    (gen.upward p b gp row.base (row.top p (gen.proper p gp).1))
  have keep := tight_mad_of_one_hit Z hw it fam.1 fam.2 hd hv gen ez e (by
    intro B hit
    obtain_dep ⟨_,j,cj,good⟩ := CheckedLaw.preserves_support Z θ hitSchema true
      (fun _ z => OneHit_d (pairing z))
      (fun _ z η => oneHit_sat_l (pairing z) z.1 η (.bound 1) .newest)
      proof hw hit it hd hv gen
    have eq : j = e := by
      funext x
      obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf row.base x
      exact qval_unique_l (cj x s cs) (chk x s cs)
    subst j
    exact good) all inj
  exact ⟨ez,e,chk,keep.1,keep.2.1⟩

theoremₛ derives_tight (proof : Derives ZFC (keepsHit θ)) :
    Derives ZFC (keepsTight θ) := by
  apply CheckedLaw.derives_support θ tightSchema true (fun _ z => TightMad_d (pairing z))
    (fun _ z η => tightMad_sat_l (pairing z) z.1 η (.bound 1) .newest)
  intro G z enum onto w X b δ F K i D V U hw fam it hd hv gen
  exact tight_of_hit z θ proof hw fam it hd hv gen

end Mad

end InfinitaryCombinatorics.CountableSupport
