import Formalizations.UniversalNull.CombinedSample
import Formalizations.UniversalNull.AssembleSampler

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable (sa : Ground.Level_d pairs w a) (sk : Ground.Level_d pairs a k)
    (sc : Ground.Level_d pairs k c) (cc : Ccc_d M pairs k B R B)
    (size : ∀ e, M.mem e D → card e a) (large : card B c)
    (height : fn h D c) (high : ArbitraryHigh_d M w c D R S h)
    (top : ∀ p, M.mem p B → ent p b R)
open RandomInput
variable (bk : Book_d M w P T) (hj : M.mem j w) (hr : M.mem r w) (sr : M.SuccessorOf r j)
variable (cat : Catalogue pairs a k c B D F L U)
    (unique : ∀ s t X b, ent s X U → ent t X U → ent s b L → ent t b L → s = t)
    (diagram : Assembles Z w P c B R D S F L U)

include py prep sa sk sc height high top bk hj hr sr cat unique diagram in
theoremₛ catalogue_witness (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b B) (ij : M.mem o j) (prices : Priced_d pairs w D R)
    (marks : TraceMarks_d pairs w a k T D R S) : Witness_d (M := M) configuration := by
  obtain ⟨chain,bound⟩ := catalogue_bounds Z prep sk sc cat unique (Assembles.combines Z diagram)
  exact combined_witness Z py prep sa sk sc chain (fun _ h => fibre_size Z prep cat h)
    bound height high top bk hj hr sr
    (fun _ low => assemble_sampler Z py prep sk sc.1 cat hb top bk hr sr ij low enum onto diagram)
    enum onto hb prices marks

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
