import Formalizations.UniversalNull.FactorFilter

/-! Realization in both directions, keeping the actual random filter, ground map, and any prescribed positive section. -/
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
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
variable (part : PositivePart_d M D V z I J)
    {Γ₀ : (Ext).Domain → Prop} (gg : Generic_d Ext A' T' A' Γ₀)
local_alias "atB" => extension_l M zf B R B
local_alias "chosen" => InputFilter Z B R D Ω Γ₀
local_alias "nextExt" => extension_l M zf I J I chosen
local_alias "nextOrd" => part_order Z alg (fun _ h => h) part
variable {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    (names : FactorNames_d M B R A T t)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (e : M.Domain → N₂.Domain)
variable {α₀ β₀ ξ₀ : M.Domain → Prop}
local_alias "valB" => Qval_d M B R B
local_alias "atI" => extension_l M zf I J I
variable (values : FactorValue Z B R b A T t Ω ι A' T' P')
    (κ : (Ext).Domain → N₂.Domain)
    (ki : Function.Injective κ) (ka : ∀ a y, N₂.mem y (κ a) ↔ ∃ x, (Ext).mem x a ∧ κ x = y)
    {y₂ : N₂.Domain} {aI : M.Domain}

include hw py stage gen gb values part onto

theoremₛ point_realizes (Z₂ : N₂.Models ZFC)
    (safe : EscapesTests (preserves_zfc_l ord Z gen) κ (ι w) P' y₂)
    (inj₂ : Function.Injective κ) (all₂ : ∀ a y, N₂.mem y (κ a) ↔ ∃ x, (Ext).mem x a ∧ κ x = y) :
    ∃ α₀, Generic_d M I J I α₀ ∧ ReadsStage M N₂ (κ ∘ ι) w Φ Ψ Ω α₀ y₂ ∧
      ∀ Y, M.mem Y D → ∀ s, hit Y s → (Ext).mem s A' → ∀ K, Closed_d Ext (ι w) P' K →
        (Ext).MemberSubset K s → InTree_d N₂ (κ (ι w)) (κ K) y₂ → α₀ Y := by
  obtain_dep ⟨_,nat,rand⟩ := factor_random Z hw py gen gb stage ι values
  have nw := image_omega_kp_l κ inj₂ all₂ (ZFC.models_zf_l ez) (ZF.modelsKP (ZFC.models_zf_l Z₂)) nat
  have gg := trace_generic ez nat rand.2.1.1 rand Z₂ κ inj₂ all₂ nw safe
  have g := input_generic Z gen values.2.2.2.1 values.2.2.2.2.1 gb stage part gg
  exact ⟨_,g,read_input_filter Z hw py gen gb stage ι enum onto gg values κ inj₂ all₂
    (filter_follows κ inj₂ all₂),fun Y hy s hs sa K ck sub hitK => ⟨hy,s,⟨sa,K,ck,sub,hitK⟩,hs⟩⟩

include gg in
theoremₛ realized_point (ga : Generic_d M I J I α₀)
    (eq : α₀ = chosen) (ha : α₀ aI)
    (e : M.Domain → (atI α₀).Domain)
    (ce : ∀ x s, Check_d M aI x s → Qval_d M I J I α₀ s (e x)) :
    ∃ θ : (Ext).Domain → (atI α₀).Domain, Function.Injective θ ∧
      (∀ a y, (atI α₀).mem y (θ a) ↔ ∃ x, (Ext).mem x a ∧ θ x = y) ∧
      (∀ x, θ (ι x) = e x) ∧
      ∃ y, (atI α₀).MemberSubset y (e w) ∧ Follows θ (ι w) Γ₀ y ∧
        ReadsStage M (atI α₀) e w Φ Ψ Ω α₀ y := by
  subst α₀
  obtain_dep ⟨_,nat,rand⟩ := factor_random Z hw py gen gb stage ι values
  have st := stage
  obtain_dep ⟨od,_,_,_,_,_,_,_,_,_,hc,_,_,_,_,ro,ba,_⟩ := st
  obtain_dep ⟨θ,ti,ta,ct,y,sy,track⟩ := input_bridge Z od gen values.2.2.2.1 values.2.2.2.2.1
    gb stage ι values.1 enum onto rand part gg nat
  have oi := part_order Z ba (fun _ h => h) part
  obtain ⟨_,hh,hi⟩ := positive_opens Z hc ro ba part.1
  have ga' := (ga.proper _ ha).1
  have gt := ga.upward aI C ha hh ((part.2 _ _).mpr ⟨ga',hh,hi _ ga'⟩)
  have over x : θ (ι x) = e x := by
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hh x
    exact qval_unique_l (ct x s cs) (check_map_change_l oi zf ga ha gt e ce _ _ cs)
  have read := read_input_filter Z hw py gen gb stage ι enum onto gg values θ ti ta track
  have same : θ ∘ ι = e := funext over
  exact ⟨θ,ti,ta,over,y,over w ▸ sy,track,same ▸ read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
