import Formalizations.UniversalNull.FullSlot
import Formalizations.UniversalNull.RandomPrincipal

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
open RandomInput
variable (names : FactorNames_d M D V A T t) (pool : Name_pool_d M D A t W)
    (step : Two_step_d M D V D b A T W C S) (enum : Nat → M.Domain)
    (onto : Function.Surjective enum) (cl : Clopen_d M w P X)
    (ck : Check_d M b w k) (cu : Check_d M b X u)
variable (xs : KPair_d M x b s) (hx : M.mem x C)
    (sp : Spans Z b w X t s (D := D) (V := V))
    (reg : Regular_d M C S B R z)

include od top names ck in
theoremₛ spans_of_slot (slot : Slot_d M D V b A t k X C x)
    (key : KPair_d M x b s) (hb : M.mem b D) :
    Spans Z b w X t s (D := D) (V := V) := by
  intro Ω gs e chk _ _ _ _ vp vs
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  exact slot_spans Z od ck slot key names.1 gb gs e chk vp vs

include od names step ck cu onto xs hx sp in
theoremₛ span_rectangle : Rect_d M D V A k u b s := by
  have nk := check_name_l M (check_range_l M zf) step.base ck
  have nu := check_name_l M (check_range_l M zf) step.base cu
  have ns : Name_d M D s := ⟨W,((two_step_mem_l step xs).mp hx).1,step.closed⟩
  apply (rect_at Z enum onto od step.base names.1 nk nu ns).mpr
  intro Ω gs gb A' i j Y va vi vj vy
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have eq := sp _ gs e chk inj full _ _ vp vy
  rw [qval_unique_l vi (chk _ _ ck),qval_unique_l vj (chk _ _ cu)]
  exact ⟨(two_step_fiber_l od zf gs step gb va Y).mpr ⟨x,b,s,hx,gb,xs,vy⟩,
    fun a ha => ((eq a).mp ha).2⟩

include hw py od top names step ck cu onto xs hx sp reg in
theoremₛ span_event (ev : RandomInput.Event_d M D V A C B k u E) :
    Rpr_d C S C x E := by
  have rect := span_rectangle Z od names step enum onto ck cu xs hx sp
  have ns : Name_d M D s := ⟨W,((two_step_mem_l step xs).mp hx).1,step.closed⟩
  refine ⟨(reg.1 _).mp ev.1,ev.2.1 _ hx _ _ xs rect,?_⟩
  intro H oh xh
  apply ev.2.2 _ ((reg.1 _).mpr oh)
  intro y hy p r yr ok
  obtain ⟨rw',pb,_⟩ := (two_step_mem_l step yr).mp hy
  have nr : Name_d M D r := ⟨W,rw',step.closed⟩
  apply oh.2.1 _ _ hx ⟨hy,proper Z hy,(two_step_le_l step hy hx yr xs).mpr ⟨pb,?_⟩⟩ xh
  apply RandomInput.forced_relation Z enum onto od pb.1 names.2.1 nr ns
  intro Ω gs gp Y' X' T' vy vx vt
  have gb := gs.upward _ _ gp step.base (top _ pb.1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := V) (z := D) (U := Ω) names.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have rand := Prefix.read_full_random Z od gs e hw py names inj full step.base gb va vt vp
  have eq := sp _ gs e chk inj full _ _ vp vx
  have iy := (rect_truth Z od gs va (chk _ _ ck) (chk _ _ cu) vy).mp ⟨p,gp,ok⟩
  have ix := (two_step_fiber_l od zf gs step gb va X').mpr ⟨x,b,s,hx,gb,xs,vx⟩
  exact (rand.2.1.2.2.2.1 _ iy.1 _ ix).mpr fun a ha =>
    (eq a).mpr ⟨((rand.1 _).mp iy.1).1.1 a ha,iy.2 _ ha⟩

include hw in
theoremₛ empty_clopen_event (alg : BooleanZF.Cba_d pairs B R z)
    (empty : ∀ p, ¬ M.mem p z) (map : ClopenMap_d pairs w P K z B R F L)
    (xe : ent X E L) (none : ¬ ∃ x, M.mem x X) : E = z := by
  obtain ⟨_,he,_,_,cover⟩ := map.2 _ _ xe
  have ez := cover z (ZF.finite_empty_l pairs zf hw empty)
    (fun _ h => (empty _ h).elim) (fun x hx => (none ⟨x,hx⟩).elim) z alg.bot_mem
    (fun _ h => (empty _ h).elim)
  exact alg.order.antisymm _ _ he alg.bot_mem ez (alg.bot_le _ he)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
