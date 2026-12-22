import Formalizations.UniversalNull.StepSection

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable {Φ Ψ Λ Δ : M.Domain}
    (col : StageColumns_d M D V f B Φ) (reg : Regular_d M C S B O z)
    (lo : ∀ i, M.mem i a ↔ M.mem i B ∧ i ≠ z)

include od pr col reg lo in
theoremₛ common_column (pi : ent p i Φ) (qj : ent q j Φ) (hm : M.mem m a)
    (mi : ent m i O) (mj : ent m j O) : Cmp_d M D V D p q := by
  obtain ⟨mb,nm⟩ := (lo _).mp hm
  obtain_dep ⟨x,hx⟩ := nonempty_open Z reg nm
  have op := (reg.1 _).mp mb
  obtain_dep ⟨r,hr,xr⟩ := pr.1.2.2 _ (op.1 _ hx).1
  obtain_dep ⟨u,ur,up⟩ := ((col _ _ pi).2.2 _ _ xr).2 (((reg.2.2 _ _).mp mi).2.2 _ hx)
  obtain_dep ⟨y,yx,yu⟩ := lift_below Z pr xr ur
  obtain_dep ⟨v,vu,vq⟩ := ((col _ _ qj).2.2 _ _ yu).2
    (((reg.2.2 _ _).mp mj).2.2 _ (op.2.1 _ _ (op.1 _ hx).1 yx hx))
  exact ⟨v,⟨vu.1,vu.2.1,od.trans _ _ _ vu.1 ur.1 (col _ _ pi).1 vu.2.2 up⟩,vq⟩

include pr col in
theoremₛ live_column (pi : ent p i Φ) (empty : ∀ x, ¬ M.mem x z)
    (ord : Cond_order_d M D V D) : i ≠ z := by
  obtain_dep ⟨x,_,xp⟩ := pr.2.1 _ (col _ _ pi).1
  have xi := ((col _ _ pi).2.2 _ _ xp).1 (ord.refl _ (col _ _ pi).1)
  exact fun eq => empty x (eq ▸ xi)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
