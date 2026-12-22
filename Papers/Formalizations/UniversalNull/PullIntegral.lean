import Formalizations.UniversalNull.PullDigits
import Formalizations.UniversalNull.JointDisintegration
import Formalizations.UniversalNull.MixedPrice

/-! Conditional integrals commute with restriction of a named charge. Two forced digit values on a common condition are compared in a single generic extension. -/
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
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R o) (dst : BooleanZF.Boolean_d pairs K L c)
    (hom : BooleanZF.Bh_d pairs A R o K L c h)
    (nt : NamedCharge_d M w D V b K L c t) (nu : NamedCharge_d M w D V b A R o u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (view : NamedCompositeView Z (D := D) (V := V) b t h u)

include Z od hb top reg hom nt nu onto view in
theoremₛ pulled_marks (left : TruthDigits_d M w D V b u A B T)
    (right : TruthDigits_d M w D V b t K B U) (xy : ent x y h) : MarkAgreement_d M w T x U y := by
  rintro n hn i hi j hj X Y mx my ⟨p,px,py⟩
  have hx := hom.function.input_mem_of_pairMember xy
  have hy := hom.function.output_mem_of_pairMember xy
  have hp := (((reg.1 _).mp (mark_mem left.1 hx hn hi mx)).1 _ px).1
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨L',vl⟩ := name_value_l (R := V) (z := D) (U := Ω) nu.1
  obtain ⟨r,xr,ni⟩ := (read_true_digit Z od gs hb top left e chk inj full vl hx hn hi mx).mpr ⟨p,gp,px⟩
  obtain ⟨s,ys,nj⟩ := (read_true_digit Z od gs hb top right e chk inj full vh hy hn hj my).mpr ⟨p,gp,py⟩
  have co := view Ω gs e chk inj full _ _ vh vl
  have xs := (co _ _).mpr ⟨e y,(image_entry_iff_l e inj full (KP.exists_pair kp) (ezD gs).1 _ _ _).mp xy,ys⟩
  have ch := read_charge Z od gs hb top e chk nu vl
  have same := ch.1.choose_spec.2.1.2 _ _ _ xr xs
  subst s
  have eq := inj ((ch.2.1 _ _ xr).1.1.1.2 _ _ _ ni nj)
  subst j
  exact ⟨fun _ h => .inl h,fun _ h => .inl h⟩

include Z hw in
theoremₛ eq_chain (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (ht : UnitReal_d pairs w t)
    (a : ValueEq_d M r s) (b : ValueEq_d M s t) : ValueEq_d M r t :=
  ⟨value_trans Z hr hs ht a.1 b.1 hw,value_trans Z ht hs hr b.2 a.2 hw⟩

include Z hw od hb top reg alg hom nt nu onto view in
theoremₛ pulled_integral (pf : Charge_d pairs w A R o f) (pq : Charge_d pairs w K L c Q)
    (margin : Marginal_d M h f Q) (jnt : IntegratesTo_d pairs w D V b B S z K L c g t Q) :
    IntegratesTo_d pairs w D V b B S z A R o g u f := by
  obtain_dep ⟨U,J,I,H,G,l,q,truth,rep,cq,cols,eq⟩ := jnt
  obtain_dep ⟨T,tab,digits⟩ := state_digits Z od hb top reg nu
  have left := force_digits Z od hb top enum onto tab digits nu
  have real := state_realizations Z od hb top reg nu digits
  have pan := rep.1
  have tr := rep.2.1
  have uf := rep.2.2.1
  obtain_dep ⟨p,cp,read⟩ := table_charge Z enum onto od hw reg alg tab real pan tr uf
  refine ⟨T,J,I,H,G,l,p,left,rep,cp,read,?_⟩
  intro x r s xr xs
  obtain_dep ⟨y,hy,xy⟩ := hom.function.2.2 _ (pf.1.choose_spec.2.input_mem_of_pairMember xr)
  obtain_dep ⟨a,_,ya⟩ := pq.1.choose_spec.2.2.2 _ hy
  obtain_dep ⟨d,_,yd⟩ := cq.1.choose_spec.2.2.2 _ hy
  obtain_dep ⟨v,sv,sm⟩ := read _ _ xs
  obtain_dep ⟨W,dw,dm⟩ := cols _ _ yd
  have hit := pulled_marks Z od hb top reg hom nt nu enum onto view left truth xy
  have sd := agrees_mean Z hw reg hit pan tr uf sv dw sm dm
  have hr := (pf.2.1 _ _ xr).1
  have hs := (cp.2.1 _ _ xs).1
  have ha := (pq.2.1 _ _ ya).1
  have hd := (cq.2.1 _ _ yd).1
  exact eq_chain Z hw hr hd hs (eq_chain Z hw hr ha hd (margin _ _ _ _ xy xr ya)
    (eq _ _ _ ya yd)) ⟨sd.2,sd.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
