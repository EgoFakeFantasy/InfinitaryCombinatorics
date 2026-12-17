import BlockPrefix
import BlockLimit
import CheckedFinite

/-! Strong splitting via interval tests over arbitrary finite support histories. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

variable (θ : UnarySchema 2)

noncomputable def schema : BinarySchema 0 := { code := closedₛ thin_m (.bound 1) .newest }

theoremₛ step (spec : Definable.Ordered.{u} θ)
    (sigma : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase → ∀ w, N.IsOmega w →
        Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
        Frechet.Sigma_d (pairing C) w (η.bound 1) (η.bound 2)) :
    CheckedLaw.Step.{u} θ Property :=
  CheckedLaw.of_sigma θ Property (fun _ z => preserve z) spec sigma

/-- Only the one-factor law is a hypothesis. Both limit arguments
are supplied here, for arbitrary internal ordinal lengths. -/
theoremₛ iteration (spec : Definable.IsCCC.{u} θ) (keep : CheckedLaw.Step.{u} θ Property) :
    CheckedLaw.AllRows.{u} θ Property :=
  CheckedLaw.iteration θ schema Property read spec keep (fun _ z => high z) (fun _ z => low z)

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
