import Formalizations.UniversalNull.FibreLive
import Formalizations.UniversalNull.PositiveGround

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
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z) (ord : Cond_order_d M U T U)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
variable (big : BooleanZF.Cba_d pairs A R z) (hom : BooleanZF.Cbh_d pairs B T z A R z L)
    (raw : ∀ p, M.mem p C ↔ M.mem p A ∧ p ≠ z) (pg : Projection_d pairs C R U T g)
    (adj : ∀ p x, ent p x g ↔ M.mem p C ∧ BooleanZF.Badj_d pairs B T A R L p x)
    (read : ∀ X, Ξ X ↔ M.mem X B ∧ ∃ p, Ω p ∧ M.mem p X)
    {N₁ : Structure.{u}} (e : M.Domain → N₁.Domain)
    {Q' : N₁.Domain} (live : Qread_d e Ω B A R z L Q')

include od gen reg alg big hom raw pg adj read live in
theoremₛ adjoint_read (v : N₁.Domain) :
    N₁.mem v Q' ↔ ∃ p, M.mem p C ∧ Accepted M g Ξ p ∧ e p = v := by
  constructor
  · intro hv
    obtain_dep ⟨p,hp,np,rfl,all⟩ := (live _).mp hv
    have hc := (raw _).mpr ⟨hp,np⟩
    obtain_dep ⟨X,_,px⟩ := pg.1.2.2 _ hc
    have pj := ((adj _ _).mp px).2
    refine ⟨p,hc,⟨X,px,(read _).mpr ⟨pj.2.1,?_⟩⟩,rfl⟩
    apply (ropen_hit_iff_all_cmp_l zf od reg.1 reg.2.2 alg.toBoolean_d reg.2.1 gen pj.2.1).mpr
    intro Y hy hit
    obtain_dep ⟨y,_,yy⟩ := hom.function.2.2 _ hy
    exact (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d hom.toBh_d pj yy).mp (all _ _ hy hit yy)
  rintro ⟨p,hp,⟨X,px,gx⟩,rfl⟩
  obtain ⟨pa,np⟩ := (raw _).mp hp
  have pj := ((adj _ _).mp px).2
  have test := ropen_hit_iff_all_cmp_l zf od reg.1 reg.2.2 alg.toBoolean_d reg.2.1 gen pj.2.1
  exact (live _).mpr ⟨p,pa,np,rfl,fun _ _ hy hit yy =>
    (badj_cmp_l zf alg.toBoolean_d big.toBoolean_d hom.toBh_d pj yy).mpr
      (test.mp ((read _).mp gx).2 _ hy hit)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
