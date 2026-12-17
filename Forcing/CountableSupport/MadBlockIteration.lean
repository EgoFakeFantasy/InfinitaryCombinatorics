import MadBlockLimit
import MadBlockLinked
import CheckedFinite

/-! The uniform gap property through an arbitrary finite support iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
local_alias "atRow" => Miller.CheckedAt Z Property w A b

/-- An exceptional family in the extension is contained in the checked
set of reports from one cone. This holds for any generic, any ground
family with the gap property, and no cardinal arithmetic hypothesis. -/
theoremₛ preserve (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (sigma : Frechet.Sigma_d pairs w D V) (gen : Generic_d M D V D U) (gb : U b)
    (keep : Protected_d pairs w A) : atRow D V U := by
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O zf gen gb
  refine ⟨ez,e,chk,?_⟩
  intro Y sub bad
  obtain_dep ⟨H,table⟩ := Miller.read_table Z O gen (gen.proper b gb).1 e chk A Y
  obtain_dep ⟨u,gu,ready⟩ := cone Z O gen ez e all inj bad table
  obtain_dep ⟨S,⟨g,hg⟩,inside⟩ := reports_small Z hw O sigma (gen.proper u gu).1 ready keep
  refine BlockSplitting.small_subset ez (X := e S) ?_ ⟨e g,image_injection_l e inj all hg⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (all A y).mp (sub y hy)
  obtain_dep ⟨t,gt,at'⟩ := (table a ha).mp hy
  obtain_dep ⟨p,gp,pu,pt⟩ := gen.directed u t gu gt
  exact (image_member_l e inj all).mpr (inside a ha
    ⟨p,(gen.proper p gp).1,pu,t,(gen.proper t gt).1,pt,at'⟩)

variable (θ : UnarySchema 2)

noncomputable def schema : BinarySchema 0 := { code := closedₛ protected_m (.bound 1) .newest }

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

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
