import Formalizations.UniversalNull.ChoosePlan
import Formalizations.UniversalNull.PrincipalPoints
import Formalizations.UniversalNull.PlanCorrect
import Formalizations.UniversalNull.RowLift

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
variable {Λ : M.Domain} (sec : Section_d pairs U T D V g l)
    (hd : M.mem d U) (high : ∀ u, M.mem u U → ent u d T)
    (hc : M.mem c C) (roof : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M U T K B z) (alg : BooleanZF.Cba_d pairs K B z)
    (ro : Regular_d M C S E R z) (big : BooleanZF.Cba_d pairs E R z)
    (pos : ∀ i, M.mem i X ↔ M.mem i K ∧ i ≠ z)
    (raw : ∀ i, M.mem i A ↔ M.mem i E ∧ i ≠ z)
    (fj : fn J P C) (fl : fn L D K) (fi : fn I P E)
    (left : ∀ v u i, ent v u l → ent v i L → Rpr_d U T U u i)
    (right : ∀ v x a, ent v x J → ent v a I → Rpr_d C S C x a)
    (base : ∀ v x i, ent v x J → ent v i q → ent x i f)

include oc pr hb top ou pg enum onto pq sec hd high hc roof reg alg ro big pos raw fj fl fi
  left right base in
theoremₛ planned_square (ready : CanPlan Z od w b U T g C S f P O q J Λ) :
    ∃ F p N, BooleanZF.Cbh_d pairs K B z E R z F ∧
      (∀ i j a, ent i a F → ent j a F → i = j) ∧
      Projection_d pairs A R X B p ∧ Section_d pairs A R X B p N ∧
      (∀ i a, ent i a N ↔ M.mem i X ∧ ent i a F) ∧
      StateSquare_d M w D V b P O q X B U A R p L I ∧
      (∀ v i a y j, ent v i q → ent i a L → ent v y I → ent y j p → j = a) ∧
      ∀ u v i a y, ent u v Λ → Rpr_d U T U u i → Rpr_d C S C v a → ent i y F → y = a := by
  obtain_dep ⟨t,nt,view,mark⟩ := choose_plan Z od pr hb pg pq ready
  have fr := plan_rows Z od pr hb top pg nt enum onto pq view
  obtain_dep ⟨H,W,Q,r,F,Y,p,N,desc,rows,img,pp,sn,col,test⟩ :=
    row_lift Z od oc pr hb top ou pg enum onto fr hd high hc roof reg alg ro big pos raw
  obtain ⟨lift,ok⟩ := plan_trace Z od pr hb top ou pg nt enum onto pq view H desc
  have marks := descend_marks Z od oc pr hb top pg nt enum onto lift ok mark
  obtain ⟨ox,hu,up⟩ := positive_opens Z hd reg alg pos
  obtain ⟨oa,_,_⟩ := positive_opens Z hc ro big raw
  obtain_dep ⟨k,fk,fk',dk,law⟩ := principal_points Z ou hd high reg pos
  obtain_dep ⟨h,_,fh,dm,rule⟩ := principal_points Z oc hc roof ro raw
  obtain ⟨comp,fl'⟩ := principal_composite Z sec.1 fk' fl law left
  obtain ⟨cross,_⟩ := principal_composite Z fj fh fi rule right
  have km := (point_map_iff Z ox up).mpr ⟨fk',dk⟩
  have tests : TestsRows M X B p S h k H :=
    fun _ _ _ _ _ ui xa => test _ _ _ _ _ (law _ _ ui) (rule _ _ xa)
  refine ⟨F,p,N,img.2.2.2.2.2.2.2.1,img.2.2.2.2.2.2.2.2.2.1,pp,sn,col,
    plan_square Z od oc pr hb top ou pg nt enum onto sec hd high ox hu up km comp pq view desc
      oa pp fh dm tests cross fl',?_,?_⟩
  · exact fun _ _ _ _ _ => plan_correct Z od oc pr hb top ou pg nt enum onto sec hd high ox up km
      comp pq view desc pp dm tests cross reg pos fk law base
  exact fun _ _ _ _ _ => marked_image Z enum onto ou hd high oc hc roof ro big rows img marks

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
