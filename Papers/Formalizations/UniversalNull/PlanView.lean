import Formalizations.UniversalNull.RatedRestrictions
import Formalizations.UniversalNull.RowLift
import Formalizations.UniversalNull.LocalPlan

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
variable (pq : Projection_d pairs P O D V q)
local_alias "liveP" => Accepted M q

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate PlanOn_d / planOn_m (w U T C S P O J H) in M using I₀ :=
  ⟪∃ T' S' O', restricted_sat_l(U,T,T') ∧ cond_order_sat_l(U,T',U) ∧
    restricted_sat_l(C,S,S') ∧ cond_order_sat_l(C,S',C) ∧
    restricted_sat_l(P,O,O') ∧ cond_order_sat_l(P,O',P) ∧
    ∃ D V b A R a f k h F, localPlan_sat_l(w,U,T',C,S',P,O',J,H,D,V,b,A,R,a,f,k,h,F)⟫

def PlanView (w b U T g C S f P O q J t : M.Domain) : Prop :=
  ∀ Ω, ∀ gen : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ U', (∀ y, (atD Ω).mem y U' ↔ ∃ u, M.mem u U ∧ liveU Ω u ∧ e u = y) →
    ∀ C', (∀ y, (atD Ω).mem y C' ↔ ∃ p, M.mem p C ∧ liveC Ω p ∧ e p = y) →
    ∀ P', (∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p P ∧ liveP Ω p ∧ e p = y) →
    ∀ H', valD Ω t H' → PlanOn_d (interp (ezD gen)) (e w) U' (e T) C' (e S) P' (e O) (e J) H'

variable (view : PlanView Z od w b U T g C S f P O q J t)

include pr hb top pg nt enum onto pq view in
theoremₛ plan_rows : ForcedRows_d M D V b U T g C S f t := by
  refine force_rows Z od pr hb top pg nt enum onto ?_
  intro Ω gs e chk inj full U' dst C' src H' vt
  obtain_dep ⟨A,nm⟩ := fibre_name Z pq hb
  obtain_dep ⟨P',va⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  have old := rating_domain Z od gs hb e chk (fun _ _ h => pq.1.input_mem_of_pairMember h) nm va
  obtain_dep ⟨R,V',_,rt,ou,rs,oc,_,_,_,_,_,_,_,_,_,_,_,_,plan⟩ :=
    view _ gs e chk inj full _ dst _ src _ old _ vt
  exact ⟨R,V',rt,ou,rs,oc,local_rows (ezD gs) plan⟩

include pr hb top pg nt enum onto pq view ou in
theoremₛ plan_trace (H : M.Domain) (desc : RowDescent_d M D V b t U C f H) :
    Descends M D V b t U C f H ∧
      ∀ Ω, Generic_d M D V D Ω → FibreRows M D V b t U T g C S f Ω :=
  ⟨(row_descent_iff Z od pr hb top nt enum onto).mp desc,
    named_fibre_rows Z od pr hb top ou pg (plan_rows Z od pr hb top pg nt enum onto pq view)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
