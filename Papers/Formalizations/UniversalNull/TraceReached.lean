import Formalizations.UniversalNull.TraceTransport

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
open RandomInput
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
variable {P' X' : N₀.Domain}
local_alias "mem" => image_member_l ι inj all
local_alias "tar" => pairing Z'

def HasKeys (M : Structure.{u}) (a w T I : M.Domain) :=
  ∀ v α i n b, M.mem α a → M.mem i w → M.mem n w →
      M.mem b T → LayerKey_d M v α i n b → M.mem v I

include hw py in
theoremₛ key_space (inf : M.IsInfiniteCardinal pairs w a) (bk : Book_d M w P T) :
    ∃ I, card I a ∧ HasKeys M a w T I := by
  obtainₛ A,pa := ⟪a × w⟫ using pairs
  obtainₛ B,pb := ⟪w × T⟫ using pairs
  obtainₛ I,pi := ⟪A × B⟫ using pairs
  have smA := ZF.infinite_product_l pairs zf hw inf (CantorMass.refl Z a) inf.2 pa
  have smB := ZF.infinite_product_l pairs zf hw inf inf.2
    (CantorMass.trans Z (countable_book Z hw py bk) inf.2) pb
  refine ⟨I,ZF.infinite_product_l pairs zf hw inf smA smB pi,?_⟩
  rintro v α i n b ha hi hn hb ⟨s,t,hs,ht,hv⟩
  exact (pi v).mpr ⟨s,(pa s).mpr ⟨α,ha,i,hi,hs⟩,t,(pb t).mpr ⟨n,hn,b,hb,ht⟩,hv⟩

include Z Z' all in
theoremₛ image_keys (keys : HasKeys M a w T I) :
    HasKeys N₀ (ι a) (ι w) (ι T) (ι I) := by
  intro v α i n b ha hi hn hb key
  obtain_dep ⟨s,hs,rfl⟩ := (all a α).mp ha
  obtain_dep ⟨j,hj,rfl⟩ := (all w i).mp hi
  obtain_dep ⟨m,hm,rfl⟩ := (all w n).mp hn
  obtain_dep ⟨c,hc,rfl⟩ := (all T b).mp hb
  obtain_dep ⟨u,ku⟩ := layer_key Z s j m c
  exact (all I v).mpr ⟨u,keys u s j m c hs hj hm hc ku,
    key_unique Z' (image_key ι all ku) key⟩

include Z Z' inj all in
theoremₛ image_layer_entry :
    LayerEntry_d N₀ (ι H) (ι α) (ι i) (ι n) (ι b) ↔ LayerEntry_d M H α i n b := by
  constructor
  · rintro ⟨v,hv,kv⟩
    obtain_dep ⟨u,ku⟩ := layer_key Z α i n b
    have eq := key_unique Z' kv (image_key ι all ku)
    exact ⟨u,(mem).mp (eq ▸ hv),ku⟩
  rintro ⟨u,hu,ku⟩
  exact ⟨ι u,(mem).mpr hu,image_key ι all ku⟩

include inj all in
theoremₛ image_tree :
    InTree_d N₀ (ι w) (ι b) (ι x) ↔ InTree_d M w b x := by
  constructor
  · intro h n hn
    obtain_dep ⟨v,hv,eq⟩ := h (ι n) ((mem).mpr hn)
    obtain_dep ⟨y,hy,rfl⟩ := (all b v).mp hv
    exact ⟨y,hy,(old_agree ι inj all).mp eq⟩
  intro h n hn
  obtain_dep ⟨m,hm,rfl⟩ := (all w n).mp hn
  obtain_dep ⟨y,hy,eq⟩ := h m hm
  exact ⟨ι y,(mem).mpr hy,(old_agree ι inj all).mpr eq⟩

include Z Z' inj all in
theoremₛ image_reached :
    Reached_d N₀ (ι w) (ι T) (ι H) (ι α) (ι i) (ι n) (ι x) ↔
      Reached_d M w T H α i n x := by
  constructor
  · rintro ⟨c,hc,h,t⟩
    obtain_dep ⟨b,hb,rfl⟩ := (all T c).mp hc
    exact ⟨b,hb,(image_layer_entry Z Z' ι inj all).mp h,(image_tree ι inj all).mp t⟩
  rintro ⟨b,hb,h,t⟩
  exact ⟨ι b,(mem).mpr hb,(image_layer_entry Z Z' ι inj all).mpr h,(image_tree ι inj all).mpr t⟩

theorem reached_congr (keys : HasKeys M a w T I) (ha : M.mem α a) (hi : M.mem i w)
    (hn : M.mem n w) (same : ∀ v, M.mem v I → (M.mem v H ↔ M.mem v K)) :
    Reached_d M w T H α i n x ↔ Reached_d M w T K α i n x := by
  constructor
  · rintro ⟨b,hb,⟨v,hv,kv⟩,t⟩
    exact ⟨b,hb,⟨v,(same v (keys v α i n b ha hi hn hb kv)).mp hv,kv⟩,t⟩
  rintro ⟨b,hb,⟨v,hv,kv⟩,t⟩
  exact ⟨b,hb,⟨v,(same v (keys v α i n b ha hi hn hb kv)).mpr hv,kv⟩,t⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
