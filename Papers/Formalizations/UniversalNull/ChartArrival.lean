import Formalizations.UniversalNull.ChartTriangle
import Formalizations.UniversalNull.SamplerName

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
variable {Γ Ω : M.Domain → Prop}
variable (sys : Fibres M B R B D S)
    (he : M.mem e D) (rel : ∀ p q, ent p q V ↔ M.mem p e ∧ M.mem q e ∧ ent p q R)
    (localGen : Generic_d M e V e Γ)
    (gen : Generic_d M B R B Ω) (matchG : ∀ p, M.mem p e → (Ω p ↔ Γ p))
local_alias "Lcl" => extension_l M zf e V e Γ
local_alias "Dst" => extension_l M zf B R B Ω
open Forest RandomInput
local_alias "E" => extension_l M zf
variable (hw₀ : M.IsOmega w) (hb : M.mem b B)

variable (gb : Ω b) (ι : M.Domain → (Dst).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B Ω s (ι x))

include Z sys he rel localGen gen matchG gb chk in
theoremₛ chart_arrives (chart : LocalChart Z e V w t (sys.restricted_order Z he rel))
    (cont : Continues Z B R b e w t f sys.order)
    (gp : Γ p) (k : M.Domain → (Lcl).Domain)
    (checks : ∀ x s, Check_d M p x s → Qval_d M e V e Γ s (k x))
    (ground : ∀ x y, (Lcl).mem y (k x) ↔ ∃ a, M.mem a x ∧ k a = y)
    {L : (Lcl).Domain} (vl : Qval_d M e V e Γ t L)
    {N : Structure.{u}} (Z' : N.Models ZFC) (σ : (Lcl).Domain → N.Domain)
    (inj : Function.Injective σ) (all : ∀ x y, N.mem y (σ x) ↔ ∃ u, (Lcl).mem u x ∧ σ u = y)
    (m : N.Domain → (Dst).Domain) (one : Function.Injective m)
    (full : ∀ x y, (Dst).mem y (m x) ↔ ∃ u, N.mem u x ∧ m u = y)
    (same : ∀ x, m (σ (k x)) = ι x)
    {x' y' P' : N.Domain} (power : N.IsPowerSetOf P' (σ (k w))) (hx : N.mem x' P') (hy : N.mem y' P')
    (pt : GraphClosure_d N (σ (k w)) (σ L) x' y')
    {F' : (Dst).Domain} (vf : Qval_d M B R B Ω f F') :
    Entry_d (Dst) (m x') (m y') F' := by
  obtain_dep ⟨l,_,ll,fixed,vals⟩ := sys.compare_fibre Z he rel localGen gen matchG gp gb k checks ι chk
  obtain_dep ⟨P,powP,ff,_⟩ := chart.2 Γ localGen p gp k checks L vl
  have pe := (localGen.proper p gp).1
  obtain_dep ⟨⟨Q,powQ,_,ext⟩,_⟩ := cont Ω gen gb ⟨p,pe,(matchG _ pe).mpr gp⟩ ι chk _ F'
    (vals L t chart.1 vl) vf
  rw [←fixed w] at powQ ext
  have agree n (hn : (Lcl).mem n (k w)) : m (σ n) = l n := by
    obtain_dep ⟨a,_,rfl⟩ := (ground _ _).mp hn
    exact (same a).trans (fixed a).symm
  have nz := preserves_zfc_l (sys.restricted_order Z he rel) Z localGen
  exact chart_triangle nz powP Z' (preserves_zfc_l sys.order Z gen) σ m l all full ll one agree
    inj ff power hx hy pt powQ ext

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
