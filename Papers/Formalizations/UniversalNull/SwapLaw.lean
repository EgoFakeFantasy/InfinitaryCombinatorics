import Formalizations.UniversalNull.BalancedExtension

/-! A forced interchange law for every charge on the checked base, with all choices of representatives quantified in the extension. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
    (ord : Cond_order_d M N O N) (hb : M.mem a N) (top : ∀ p, M.mem p N → ent p a O)
    (nt : NamedCharge_d M w N O a K H z τ)
    (nu : NamedCharge_d M w N O a D V z u)
    (nv : NamedCharge_d M w N O a K₂ H₂ z v)
    (nt₂ : NamedCharge_d M w N O a D₂ V₂ z u₂)
    (sect : SectionView Z ord w a K H z X τ u)
    (pull : NamedCompositeView Z (D := N) (V := O) a u δ v)
    (sect₂ : SectionView Z ord w a K₂ H₂ z X₂ v u₂)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
variable (balanced : ∀ γ, Charge_d pairs w K H z γ →
      BalancedPair_d pairs w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s γ)
    {Γ : M.Domain → Prop} (gs : Generic_d M N O N Γ)
local_alias "ext" => extension_l M zf N O N Γ
local_alias "ez" => preserves_zfc_l ord Z gs
local_alias "ip" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable (ι : M.Domain → (ext).Domain)
    (chk : ∀ x t, Check_d M a x t → Qval_d M N O N Γ t (ι x))
    (inj : Function.Injective ι)
    (full : ∀ x v, (ext).mem v (ι x) ↔ ∃ y, M.mem y x ∧ ι y = v)

open YesMetaZFC.SetTheory.InnerModel
attribute [local simp] ck_force_at_closed_l

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate SwapLaw_d / swapLaw_m (w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s) bound in M using L₀ :=
  ⟪∀ γ, charge_sat_l(w,K,H,z,γ) →
    balancedPair_sat_l(w,K,H,z,D,V,K₂,H₂,D₂,V₂,X,X₂,δ,s,γ) ∧
    ∀ σ α φ, charge_sat_l(w,D,V,z,σ) → sectionIntegral_sat_l(w,K,H,z,γ,X,σ) →
      charge_sat_l(w,K₂,H₂,z,α) → marginal_sat_l(δ,α,σ) →
      charge_sat_l(w,D₂,V₂,z,φ) → sectionIntegral_sat_l(w,K₂,H₂,z,α,X₂,φ) →
      marginal_sat_l(s,φ,φ)⟫

variable (M : Structure.{u}) in
set_predicate SwapPersists_d / swapPersists_m (w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s) in M :=
  ⟪∀ N O a, cond_order_sat_l(N,O,N) → a ∈ N → (∀ p ∈ N, entry_sat_l(p,a,O)) →
    checkedRow_sat_l[⟨swapLaw_m,swapLaw_m_freeClosed⟩]
      (rowₛ[w,K,H,z,D,V,K₂,H₂,D₂,V₂,X,X₂,δ,s],N,O,a)⟫

include hw py onto stage stage₂ table table₂ cols hb top sw balanced chk inj full in
theoremₛ read_swap_law :
    SwapLaw_d (ip ez) (ι w) (ι K) (ι H) (ι z) (ι D) (ι V) (ι K₂) (ι H₂) (ι D₂) (ι V₂) (ι X) (ι X₂) (ι δ) (ι s) := by
  intro γ cost
  have witness := balanced_extension Z hw py enum onto stage stage₂ table table₂ cols
    ord hb top sw balanced gs ι chk inj full cost
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have fd : (ext).IsSetFunctionFromTo (ip ez) (ι δ) (ι K₂) (ι D) :=
    image_function_l ι inj full cols.1.function
  have fs : (ext).IsSetFunctionFromTo (ip ez) (ι s) (ι D₂) (ι D₂) :=
    image_function_l ι inj full sw.function
  refine ⟨witness,fun _ _ _ => all_balanced ez nat fd fs ?_ ?_ cost witness⟩
  · intro x hx n hn
    obtain_dep ⟨y,hy,rfl⟩ := (full _ _).mp hx
    obtain_dep ⟨m,hm,rfl⟩ := (full _ _).mp hn
    obtain_dep ⟨U,cut⟩ := all_section_cuts Z hw enum onto stage table y hy m hm
    exact ⟨ι U,checked_digit_cuts Z ez ι inj full cut⟩
  intro x hx n hn
  obtain_dep ⟨y,hy,rfl⟩ := (full _ _).mp hx
  obtain_dep ⟨m,hm,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨U,cut⟩ := all_section_cuts Z hw enum onto stage₂ table₂ y hy m hm
  exact ⟨ι U,checked_digit_cuts Z ez ι inj full cut⟩

include hw py onto stage stage₂ table table₂ cols sw balanced in
theoremₛ swap_persists : SwapPersists_d M w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s := by
  intro N O a od ha high
  let args : Fin 14 → M.Domain := Surface.sp_cons w (Surface.sp_cons K (Surface.sp_cons H (Surface.sp_cons z (Surface.sp_cons D (Surface.sp_cons V (Surface.sp_cons K₂ (Surface.sp_cons H₂ (Surface.sp_cons D₂ (Surface.sp_cons V₂ (Surface.sp_cons X (Surface.sp_cons X₂ (Surface.sp_cons δ (Surface.sp_cons s (Fin.elim0))))))))))))))
  obtain_dep ⟨ρ,checks,names⟩ := check_env_l zf ha args
  refine ⟨ρ.bound,checks,?_⟩
  apply forces_countable_l od zf enum onto swapLaw_m swapLaw_m_freeClosed
    ⟨ρ.bound,fun _ => N⟩ (fun i => names (.bound i)) ha (proper Z ha)
  intro Ω g ga η val
  obtain_dep ⟨e,ce,all,ei⟩ := check_map_l od zf g ga
  have zz := preserves_zfc_l od Z g
  have eq : η.bound = e ∘ args := funext (fun i => qval_unique_l (val i) (ce _ _ (checks i)))
  apply (swapLaw_sat_l (ip zz) zz.1 η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  exact read_swap_law Z hw py enum onto stage stage₂ table table₂ cols od ha high sw balanced g e ce ei all

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
