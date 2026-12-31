import Formalizations.UniversalNull.MissingCover

/-! Boolean operations on represented random events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)

include hw random reg in
theoremₛ event_le (ab : M.mem a B) (bb : M.mem b B)
    (mx : Meas_d pairs w P X) (xa : Represents_d pairs w P D X a)
    (yb : Represents_d pairs w P D Y b) : ent a b S ↔ Almost_d pairs w P X Y := by
  rw [← represents_order Z hw random mx xa yb,reg.2.2]
  exact ⟨fun h => h.2.2,fun h => ⟨ab,bb,h⟩⟩

include hw random reg alg in
theoremₛ events_disjoint (ab : M.mem a B) (bb : M.mem b B)
    (xa : Represents_d pairs w P D X a) (yb : Represents_d pairs w P D Y b)
    (dis : ∀ x, M.mem x X → ¬ M.mem x Y) : BooleanZF.Meet_d pairs B S a b z := by
  obtain ⟨d,m⟩ := alg.meet _ _ ab bb
  suffices d = z from this ▸ m
  by_contra nz
  obtain ⟨T,td⟩ := Insertion.nonempty_open Z reg nz
  obtain ⟨ta,tb⟩ := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d ab bb m T).mp td
  obtain ⟨hd,hx⟩ := (xa _).mp ta
  obtain ⟨x,xx,xy⟩ := common_point Z hw random hd hx ((yb _).mp tb).2
  exact dis x xx xy

include hw random reg alg in
theoremₛ events_join (ab : M.mem a B) (bb : M.mem b B) (cb : M.mem c B)
    (mx : Meas_d pairs w P X) (my : Meas_d pairs w P Y) (mt : Meas_d pairs w P T)
    (xa : Represents_d pairs w P D X a) (yb : Represents_d pairs w P D Y b)
    (tc : Represents_d pairs w P D T c)
    (un : ∀ x, M.mem x T ↔ M.mem x X ∨ M.mem x Y) : BooleanZF.Join_d pairs B S a b c := by
  have ac := (event_le Z hw random reg ab cb mx xa tc).mpr
    (almost_incl Z hw P fun x h => (un _).mpr (.inl h))
  have bc := (event_le Z hw random reg bb cb my yb tc).mpr
    (almost_incl Z hw P fun x h => (un _).mpr (.inr h))
  refine ⟨cb,?_⟩
  intro d db
  refine ⟨fun cd => ⟨alg.order.trans _ _ _ ab cb db ac cd,alg.order.trans _ _ _ bb cb db bc cd⟩,?_⟩
  rintro ⟨ad,bd⟩
  obtain ⟨R,_,rd⟩ := open_represents Z hw random ((reg.1 _).mp db)
  apply (event_le Z hw random reg cb db mt tc rd).mpr
  intro i hi
  obtain ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain ⟨U,eu,ux⟩ := (event_le Z hw random reg ab db mx xa rd).mp ad _ hj
  obtain ⟨V,ev,vy⟩ := (event_le Z hw random reg bb db my yb rd).mp bd _ hj
  obtain ⟨E,ee,cut⟩ := error_add Z hw random.2.1.1 hj sj.predecessor_mem eu ev
  exact ⟨E,ee,fun x xt xr => (cut _).mpr (((un x).mp xt).imp
    (fun xx => ux x xx xr) (fun xy => vy x xy xr))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
