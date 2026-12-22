import Formalizations.UniversalNull.SlopeOnBase
import Formalizations.UniversalNull.RecurringSlice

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
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)
variable (prof : Profile_d pairs w J h)
    (tab : Table_d M w A B T) (digits : StateDigits Z od b t w A T)
    (col : Column_d pairs w J G T x h)
    (pg' : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j))
variable (nt : NamedCharge_d M w D V b A R o t)
    (view : FilteredView Z od b w B L A R o J F H t)

include hw od reg alg big emb mono tr ultra onto tab digits col pg' lift view in
theoremₛ slope_dense (hx : M.mem x A) (n : Mesh Z hw)
    (xb : M.mem X B) (nz : X ≠ z) :
    ∃ Y y, M.mem Y B ∧ Y ≠ z ∧ ent Y X S ∧ ent Y y L ∧ SlopeBase_d pairs h H F n.val x y := by
  obtain_dep ⟨p,px⟩ := nonempty_open Z reg nz
  have hp := (((reg.1 _).mp xb).1 _ px).1
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  obtain_dep ⟨e,H',K,chk,inj,full,vh,code,read⟩ := digits Ω gs
  obtain_dep ⟨Γ,trace,uval⟩ := view _ gs e chk inj full _ vh
  have ez := ezD gs
  have ex := (image_member_l e inj full).mpr hx
  obtain_dep ⟨_,_,ff⟩ := uval.1.1
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ ex
  have pay := (code _ ex _).mpr xr
  obtain_dep ⟨l,hl,nl⟩ := pay.1.1.2.2 _ ((image_member_l e inj full).mpr n.mem)
  obtain_dep ⟨d,hd,rfl⟩ := (full w l).mp hl
  let k : Mesh Z hw := ⟨d,hd⟩
  obtain_dep ⟨C,cb,mark,_⟩ := tab _ hx _ n.mem _ k.mem
  have gc := (read x hx r pay _ n.mem _ k.mem _ mark).mpr nl
  have gb := generic_completion Z od reg gs
  obtain_dep ⟨W,⟨wb,hit⟩,wx,wc⟩ := gb.directed X C ⟨xb,p,gp,px⟩ ⟨cb,gc⟩
  obtain_dep ⟨Y,y,yb,ne,yw,yy,recur⟩ :=
    recurring_slice Z hw od gs reg alg big emb mono tr ez e inj full trace uval n k xr nl wb hit
  exact ⟨Y,y,yb,ne,alg.order.trans _ _ _ yb wb xb yw wx,yy,
    slope_from_mark Z hw tr ultra col pg' lift n k mark cb (alg.order.trans _ _ _ yb wb cb yw wc) yy recur⟩

include hw od reg alg big emb mono pan tr ultra exhaust onto tab digits col pg' lift view in
theoremₛ slope_exhaust (hx : M.mem x A) (n : Mesh Z hw)
    (wb : M.mem W B) (nz : W ≠ z) :
    ∃ X Y a d, ent X a L ∧ ent Y d L ∧ BooleanZF.Meet_d pairs B S X Y z ∧
      BooleanZF.Join_d pairs B S X Y W ∧ SlopeBase_d pairs h H F n.val x a ∧
      ¬ Frequent_d pairs H F n.val d := by
  let m := n.val
  obtainₛ E,cut := ⟪X ∈ B | entry_sat_l(X,W,S) ∧
    ∃ a, entry_sat_l(X,a,L) ∧ slopeBase_sat_l(h,H,F,m,x,a)⟫ using pairs
  have dense P (pb : M.mem P B) (pn : P ≠ z) (pw : ent P W S) :
      ∃ X, M.mem X E ∧ X ≠ z ∧ ent X P S := by
    obtain_dep ⟨X,a,xb,xn,xp,xa,sl⟩ :=
      slope_dense Z hw od reg alg big emb mono tr ultra enum onto tab digits col pg' lift view hx n pb pn
    exact ⟨X,(cut _).mpr ⟨xb,alg.order.trans _ _ _ xb pb wb xp pw,a,xa,sl⟩,xn,xp⟩
  have add X (xs : M.mem X E) Y (ys : M.mem Y E)
      (dis : BooleanZF.Meet_d pairs B S X Y z) U (join : BooleanZF.Join_d pairs B S X Y U) :
      M.mem U E := by
    obtain_dep ⟨_,xw,a,xa,l⟩ := (cut _).mp xs
    obtain_dep ⟨_,yw,d,yd,r⟩ := (cut _).mp ys
    obtain_dep ⟨u,_,uu⟩ := emb.function.2.2 _ join.1
    exact (cut _).mpr ⟨join.1,(join.2 _ wb).mpr ⟨xw,yw⟩,u,uu,
      slope_base_union Z hw alg big emb pan tr col.1 n xa yd uu dis join l r⟩
  obtain_dep ⟨X,xe,Y,yb,dis,join,small⟩ := exhaust _ wb nz E
    (fun _ h => ((cut _).mp h).1) (fun _ h => ((cut _).mp h).2.1) dense add _ n.mem
  obtain_dep ⟨_,_,a,xa,sl⟩ := (cut X).mp xe
  obtain_dep ⟨d,_,yd⟩ := emb.function.2.2 _ yb
  exact ⟨X,Y,a,d,xa,yd,dis,join,sl,small _ yd⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
