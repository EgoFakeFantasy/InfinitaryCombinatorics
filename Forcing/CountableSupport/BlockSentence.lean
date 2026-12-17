import BlockIteration

/-! The interval preservation sentence and its use over any ground. -/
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

/-- Every ground family satisfying the uniform interval test keeps it
in every row of the finite support iteration. -/
noncomputable def forced : Sentence := CheckedLaw.forced θ schema

theoremₛ derives (spec : Definable.IsCCC.{0} θ) (step : CheckedLaw.Step.{0} θ Property) :
    Derives ZFC (forced θ) :=
  CheckedLaw.derives θ schema Property read (iteration θ spec step)

/-- Apply the derived sentence over an arbitrary ground structure in
any universe. The enumeration used by the proof of derivability has
disappeared. -/
theoremₛ preserves (proof : Derives ZFC (forced θ))
    {ω W i} {U : M.Domain → Prop} (hw : M.IsOmega ω)
    (thin : Thin_d pairs ω W)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z Property ω W b D V U :=
  CheckedLaw.preserves Z θ schema Property read proof hw thin it hd hv gen

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
