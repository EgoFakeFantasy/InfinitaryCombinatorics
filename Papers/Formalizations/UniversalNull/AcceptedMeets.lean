import Formalizations.UniversalNull.OrderLabelTrials
import Formalizations.UniversalNull.FibreRows

/-! Positive labels have compatible meets, as do their actual quotients by a projected generic. -/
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
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing Birth
variable (oc : Cond_order_d M C S C) (hc : M.mem c C) (top : ∀ p, M.mem p C → ent p c S)
    (ro : Regular_d M C S A R z) (voter : State_d pairs A R z U)
    (infima : CompatibleMeets M C S)
variable (pr : Projection_d pairs C S D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    {N₀ : Structure.{u}} (ι : M.Domain → N₀.Domain)
    {P' S' : N₀.Domain} (src : ∀ y, N₀.mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ι p = y)
    (op : ∀ p q, N₀.mem (ι p) P' → N₀.mem (ι q) P' →
        (Entry_d N₀ (ι p) (ι q) S' ↔ ent p q S))

theoremₛ positive_meets (alg : Cba_d pairs A R z) (pos : PositivePart_d M A R z C S) :
    CompatibleMeets M C S := by
  rintro p q hp hq ⟨x,sx,xq⟩
  obtain ⟨hx,nx⟩ := (pos.1 _).mp sx.1
  obtain_dep ⟨d,m⟩ := alg.meet p q ((pos.1 _).mp hp).1 ((pos.1 _).mp hq).1
  have lower y (hy : M.mem y C) (yp : ent y p S) (yq : ent y q S) :=
    (m.2 y ((pos.1 _).mp hy).1).mpr ⟨((pos.2 _ _).mp yp).2.2,((pos.2 _ _).mp yq).2.2⟩
  have hd := (pos.1 _).mpr ⟨m.1,fun eq => nx (alg.order.antisymm _ _ hx alg.bot_mem
    (eq ▸ lower x sx.1 sx.2.2 xq) (alg.bot_le _ hx))⟩
  obtain ⟨dp,dq⟩ := meet_bounds_d pairs alg.order m
  exact ⟨d,hd,(pos.2 _ _).mpr ⟨hd,hp,dp⟩,(pos.2 _ _).mpr ⟨hd,hq,dq⟩,
    fun y hy yp yq => (pos.2 _ _).mpr ⟨hy,hd,lower y hy yp yq⟩⟩

include infima pr gen src op in
theoremₛ accepted_meets : CompatibleMeets N₀ P' S' := by
  rintro p q hp hq ⟨x,sx,xq⟩
  obtain_dep ⟨a,ha,_,rfl⟩ := (src _).mp hp
  obtain_dep ⟨b,hb,_,rfl⟩ := (src _).mp hq
  obtain_dep ⟨r,hr,ar,rfl⟩ := (src _).mp sx.1
  have ra := (op _ _ sx.1 hp).mp sx.2.2
  have rb := (op _ _ sx.1 hq).mp xq
  obtain_dep ⟨d,hd,da,db,lower⟩ := infima a b ha hb ⟨r,⟨hr,proper Z hr,ra⟩,rb⟩
  have h := (src _).mpr ⟨d,hd,live_up Z pr gen ar hd (lower _ hr ra rb),rfl⟩
  refine ⟨ι d,h,(op _ _ h hp).mpr da,(op _ _ h hq).mpr db,?_⟩
  intro y hy ya yb
  obtain_dep ⟨s,hs,_,rfl⟩ := (src _).mp hy
  exact (op _ _ hy h).mpr (lower _ hs ((op _ _ hy hp).mp ya) ((op _ _ hy hq).mp yb))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
