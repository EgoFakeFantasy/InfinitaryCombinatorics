import Formalizations.UniversalNull.PositiveVertical
import Formalizations.UniversalNull.PositiveBase
import Formalizations.UniversalNull.FubiniPoint

/-! Preserve a prescribed positive packed condition through two successive generic extensions. All vertical choices use the full random order of the intermediate model. -/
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
open Forest Insertion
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

include hw py random in
theoremₛ horizontal_condition (split : BitSplit_d pairs w f g) (hs : M.mem s D) :
    ∃ K U r H B d, M.MemberSubset K s ∧ Closed_d M w P K ∧
      (∀ z, M.mem z U ↔ M.mem z P ∧ ¬ M.mem z K) ∧
      M.mem r w ∧ (∀ X, M.mem X H ↔ NearlyFull_d pairs w P r X) ∧
      RectBase_d M w P f g U H B ∧ M.mem d D ∧
      (∀ x, M.mem x d ↔ M.mem x P ∧ ¬ M.mem x B) := by
  obtain_dep ⟨K,ks,ck⟩ := closed_condition Z hw py random hs
  obtainₛ U,cut := ⟪z ∈ P | z ∉ K⟫
  have pos := ((random.1 K).mp ks.1).2
  obtain_dep ⟨r,H,B,d,hr,book,base,comp,large⟩ := positive_base Z hw py split ck.1 pos
    (U := U) (fun z hz e => ((cut z).mp e).2 hz)
  have cd := complement_of_open (rect_base_open base) comp
  exact ⟨K,U,r,H,B,d,(random.2.1.2.2.2.1 _ ks.1 _ hs).mp ks.2.2,ck,cut,hr,book,base,
    (random.1 d).mpr ⟨measurable_closed Z hw random cd,large⟩,comp⟩

include hw py Z' inj all nat py' in
theoremₛ vertical_condition (pt : M'.mem x' P')
    (hr : M.mem r w) (book : ∀ X, M.mem X H ↔ NearlyFull_d pairs w P r X)
    (base : RectBase_d M w P f g U H B)
    (cut : ∀ x, M.mem x d ↔ M.mem x P ∧ ¬ M.mem x B)
    (hit : InTree_d M' (ι w) (ι d) x') (rand : Full_d tar (ι w) P' C' V') :
    ∃ O v, VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O ∧ M'.mem v C' ∧
      ∀ y, M'.mem y v ↔ M'.mem y P' ∧ ¬ M'.mem y O := by
  obtain_dep ⟨O,vo⟩ := vertical_exists Z' (ι w) P' (ι P) (ι f) (ι g) (ι U) x'
  obtainₛ v,comp := ⟪y ∈ P' | y ∉ O⟫
  have cv := complement_of_open (vertical_open vo) comp
  have pos := positive_vertical Z hw py Z' ι inj all nat py' pt vo hr book base
    (misses_open ι inj all cut hit) comp
  exact ⟨O,v,vo,(rand.1 _).mpr ⟨measurable_closed Z' nat rand cv,pos⟩,comp⟩

include inj all kinj kall in
theoremₛ composite_members (x : M.Domain) (u : M''.Domain) :
    M''.mem u (κ (ι x)) ↔ ∃ t, M.mem t x ∧ κ (ι t) = u := by
  constructor
  · intro h
    obtain_dep ⟨v,hv,rfl⟩ := (kall _ _).mp h
    obtain_dep ⟨t,ht,rfl⟩ := (all x _).mp hv
    exact ⟨t,ht,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact (image_member_l κ kinj kall).mpr ((mem).mpr ht)

include Z Z' inj all nat Z'' kinj kall in
theoremₛ merge_through (split : BitSplit_d pairs w f g)
    (comp : ∀ x, M.mem x U ↔ M.mem x P ∧ ¬ M.mem x K) (vo : vert)
    (cut : ∀ y, M'.mem y V' ↔ M'.mem y P' ∧ ¬ M'.mem y O')
    (hit : InTree_d M'' (κ (ι w)) (κ V') y'')
    (rx : BitRead_d M'' (κ (ι w)) (κ (ι f)) z'' (κ x'))
    (ry : BitRead_d M'' (κ (ι w)) (κ (ι g)) z'' y'') :
    InTree_d M'' (κ (ι w)) (κ (ι K)) z'' := by
  apply follows_by_miss (κ ∘ ι) (kinj.comp inj) (composite_members ι inj all κ kinj kall) comp
  exact fun bad => misses_open κ kinj kall cut hit (merge_inside Z' nat Z'' κ kinj kall
    (image_bit_split Z Z' ι inj all split) vo rx ry bad)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
