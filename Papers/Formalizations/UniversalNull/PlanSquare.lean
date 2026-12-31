import Formalizations.UniversalNull.RawRate
import Formalizations.UniversalNull.AfterSection
import Formalizations.UniversalNull.PlanOver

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
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
variable (sec : Section_d pairs U T D V g l) (hd : M.mem d U) (high : ∀ u, M.mem u U → ent u d T)
    (ox : Cond_order_d M X B X) (hc : M.mem c X) (roof : ∀ i, M.mem i X → ent i c B)
    (km : PointMap_d pairs U T X B c k) (comp : Composite_d M l k L)

variable (pq : Projection_d pairs P O D V q)
    (view : PlanView Z od w b U T g C S f P O q J t)
    (desc : RowDescent_d M D V b t U C f H)
    (oa : Cond_order_d M A R A) (pp : Projection_d pairs A R X B p)
    (hm : fn h C A) (dm : Dmap_d C S C A R A h)
    (test : TestsRows M X B p S h k H) (col : Composite_d M J h I)
    (fl : fn L D X)

include oc pr hb top ou pg nt enum onto sec hd high ox hc roof km comp pq view desc oa pp hm dm test col fl in
theoremₛ plan_square : StateSquare_d M w D V b P O q X B c A R p L I := by
  refine square_by_choice Z enum onto ox pp hc roof fl ?_
  intro s v nr sv Ξ gg ι ce ii all Q' dst K vk
  have ez := preserves_zfc_l ox Z gg
  obtain_dep ⟨Γ,gu,push,iso,e,chk,inj,full,m,mi,mf,same,vals⟩ :=
    after_section Z od hb top ou pg sec hd high ox hc roof km comp gg ι ce
  have gen := project_generic Z od pg gu
  obtain_dep ⟨K',vs⟩ := name_value_l (R := V) (z := D) (U := projected M D V g Γ) nr.1
  obtain_dep ⟨P',old,rate⟩ := name_at Z od gen hb top nr e chk inj full vs
  obtain_dep ⟨Y,N,live,price,ag⟩ :=
    plan_over Z od oc pr gen hb top ou pg nt enum onto pq view desc gu rfl hd high
      e chk inj full old rate ez m mi mf ι same iso
  obtain_dep ⟨R',res,oq⟩ := mask_suborder Z ez ι ii all oa dst
  rw [qval_unique_l vk (vals _ _ _ vs sv)]
  exact raw_rate Z ez ι ii all oa oc pp gg dm ox ((point_map_iff Z ox roof).mp km).2
    gu push test hm dst oq res live price ag col

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
