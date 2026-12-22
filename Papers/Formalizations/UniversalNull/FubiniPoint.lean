import Formalizations.UniversalNull.VerticalTests
import Formalizations.UniversalNull.MergeModulus

/-! Two successive random inputs avoid every original test when packed into one real, for any old partition of the bit positions. -/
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
variable {M'' : Structure.{u}} (Z'' : M''.Models ZFC) (κ : M'.Domain → M''.Domain)
    (kinj : Function.Injective κ) (kall : ∀ x y, M''.mem y (κ x) ↔ ∃ t, M'.mem t x ∧ κ t = y)
    {y'' z'' P'' : M''.Domain}

include hw Z' inj all in
theoremₛ merge_inside (split : BitSplit_d pairs w f g) (vo : VerticalOpen_d M w P Q f g U x O)
    (rx : BitRead_d M' (ι w) (ι f) z' (ι x)) (ry : BitRead_d M' (ι w) (ι g) z' y')
    (hit : ∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι Q) (ι U) n z') :
    ∃ m, M'.mem m (ι w) ∧ Inside_d M' (ι P) (ι O) m y' := by
  obtain_dep ⟨n,hn,inside⟩ := hit
  obtain_dep ⟨l,hl,rfl⟩ := (all w n).mp hn
  obtain_dep ⟨m,hm,bound⟩ := merge_bound Z hw split hl
  have src k (hk : M'.mem k (ι l)) :
      ∃ i, M'.mem i (ι m) ∧ (Entry_d M' i k (ι f) ∨ Entry_d M' i k (ι g)) := by
    obtain_dep ⟨j,hj,rfl⟩ := (all l k).mp hk
    obtain_dep ⟨i,hi,ij⟩ := bound j hj
    exact ⟨ι i,(mem).mpr hi,ij.imp (edge _ _ _).mp (edge _ _ _).mp⟩
  refine ⟨ι m,(mem).mpr hm,?_⟩
  intro v hv yv
  obtain_dep ⟨u,hu,rfl⟩ := (all P v).mp hv
  apply (mem).mpr
  refine (vo u).mpr ⟨hu,m,hm,?_⟩
  intro t ht a b ax ay xa ub
  have agree := merge_agreement src rx ry (image_bit Z Z' ι inj all ax)
    (image_bit Z Z' ι inj all ay) ((old_agree ι inj all).mpr xa)
    (link yv ((old_agree ι inj all).mpr ub))
  exact (mem).mp (inside _ ((mem).mpr ht) agree)

include hw py Z' inj all nat py' Z'' kinj kall in
theoremₛ fubini_point (split : BitSplit_d pairs w f g) (pt : M'.mem x' P')
    (first : EscapesTests Z ι w P x') (second : EscapesTests Z' κ (ι w) P' y'')
    (rx : BitRead_d M'' (κ (ι w)) (κ (ι f)) z'' (κ x'))
    (ry : BitRead_d M'' (κ (ι w)) (κ (ι g)) z'' y'') :
    EscapesTests Z (κ ∘ ι) w P z'' := by
  intro H test
  obtain_dep ⟨J,small,law⟩ := vertical_tests Z hw py Z' ι inj all nat py' split pt first test
  obtain_dep ⟨O,ho,avoid⟩ := second J small
  obtain_dep ⟨U,hu,vo⟩ := law O ho
  exact ⟨U,hu,fun hit => avoid (merge_inside Z' nat Z'' κ kinj kall
    (image_bit_split Z Z' ι inj all split) vo rx ry hit)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
