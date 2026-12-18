import CategoryPreservation
import MillerTrace

/-! The Miller iteration preserves nonmeagerness at every row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable (θ₀ : UnarySchema 2)

noncomputable def keepsNonmeager : Sentence := CheckedLaw.atStages θ₀ schema true

/-- There is no external enumeration hypothesis in the statement.
The internal length and the ground nonmeager set are unrestricted. -/
theoremₛ preserves (proof : Derives ZFC (keepsNonmeager θ₀))
    {G₀ : M.Domain → Prop} (hw : M.IsOmega w) (pos : Nonmeager_d pairs w X)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema θ₀))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D G₀) :
    Miller.CheckedAt Z Property w X b D V G₀ :=
  CheckedLaw.preserves_support Z θ₀ schema true Property read proof hw pos it hd hv gen

theoremₛ derives_nonmeager (spec : Definable.Ordered.{0} θ₀)
    (proper : Definable.IsProper.{0} θ₀) (guide : RowQuotient.Guides.{0} θ₀) :
    Derives ZFC (keepsNonmeager θ₀) := by
  apply CheckedLaw.derives_support _ _ _ Property read
  intro N C enum onto w X b δ F K i D V G hw pos it hd hv gen
  obtain ⟨rule,pr⟩ := rules C hw (Definable.factor C θ₀ proper (Definable.nilEnv w))
  exact preserve_trace C enum onto hw rule pr it hd hv
    (fun _ => RowQuotient.trace_seed_for C spec guide enum onto hw it hd hv) pos gen

/-- Countable support Miller iterations preserve every old nonmeager
subset of Baire space. The successor trace and properness proofs are
shared with the simultaneous splitting calculation. -/
theoremₛ derives_millerNonmeager : Derives ZFC (keepsNonmeager Miller.formula) :=
  derives_nonmeager _ Miller.ordered Miller.presentation.projections RowQuotient.miller_guides

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
