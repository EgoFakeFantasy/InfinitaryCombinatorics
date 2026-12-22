import Formalizations.UniversalNull.StageFilter
import Formalizations.UniversalNull.FubiniThrough

/-! Reopening a tree and then testing it in a further extension gives the original tree test. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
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
open Forest Insertion Samples
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'
variable {O' X' Y' C' I' V' U' y' z' : M'.Domain}
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "vert" => VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O'

include inj all in
theoremₛ expand_tree (sub : M.MemberSubset U P) (exp : Expand_d M w P U Y) :
    InTree_d M' (ι w) (ι Y) x' ↔ InTree_d M' (ι w) (ι U) x' := by
  constructor
  · intro hit k hk
    obtain_dep ⟨n,hn,rfl⟩ := (all w k).mp hk
    obtain_dep ⟨v,hv,ev⟩ := hit _ hk
    obtain_dep ⟨a,ha,rfl⟩ := (all Y v).mp hv
    obtain_dep ⟨b,hb,ab⟩ := ((exp a).mp ha).2 n hn
    exact ⟨ι b,(mem).mpr hb,link ev ((old_agree ι inj all).mpr ab)⟩
  intro hit k hk
  obtain_dep ⟨v,hv,ev⟩ := hit k hk
  obtain_dep ⟨a,ha,rfl⟩ := (all U v).mp hv
  exact ⟨ι a,(mem).mpr ((exp a).mpr ⟨sub a ha,fun n _ => ⟨a,ha,agree_self n a⟩⟩),ev⟩

include inj all in
theoremₛ image_tree_iff : InTree_d M' (ι w) (ι U) (ι x) ↔ InTree_d M w U x := by
  constructor
  · intro h n hn
    obtain_dep ⟨y,hy,ag⟩ := h _ ((mem).mpr hn)
    obtain_dep ⟨u,hu,rfl⟩ := (all U y).mp hy
    exact ⟨u,hu,(old_agree ι inj all).mp ag⟩
  intro h n hn
  obtain_dep ⟨m,hm,rfl⟩ := (all w n).mp hn
  obtain_dep ⟨y,hy,ag⟩ := h m hm
  exact ⟨ι y,(mem).mpr hy,(old_agree ι inj all).mpr ag⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
