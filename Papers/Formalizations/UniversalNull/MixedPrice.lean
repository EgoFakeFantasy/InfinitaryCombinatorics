import Formalizations.UniversalNull.CoreOrder
import Formalizations.UniversalNull.RandomRows
import Formalizations.UniversalNull.QuotedIntegral

/-! The law on rectangles gives the old random marginal even when the
probability on the first forcing is only finitely additive. -/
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
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (top : ∀ p, M.mem p B → ent p b R) (src : BooleanZF.Cba_d pairs K H z)
    {σ τ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate RectangleLaw_d / rectangleLaw_m (w D V F h g u) in M using I₀ :=
  ⟪∀ a x r Y y d s t, entry_sat_l(a,x,h) → entry_sat_l(a,r,g) → entry_sat_l(Y,y,F) →
    BooleanZF.meet_sat_d(D,V,x,y,d) → entry_sat_l(y,s,u) → entry_sat_l(d,t,u) →
    productValue_sat_l(w,r,s,t)⟫

variable (M : Structure.{u}) in
set_predicate Marginal_d / marginal_m (F g u) in M :=
  ⟪∀ Y x r s, entry_sat_l(Y,x,F) → entry_sat_l(Y,r,g) → entry_sat_l(x,s,u) → valueEq_sat_l(r,s)⟫
end

include reg alg pr base emb hw in
theoremₛ second_marginal_charge (pg : Probability_d pairs w I J z g)
    (pu : Charge_d pairs w D V z u) (mix : RectangleLaw_d pairs w D V F h g u) :
    Marginal_d M h g u := by
  have bc : ent B C F := (emb.2.1 _ _).mpr ⟨(base.1 _).mpr (Forest.full_open Z B R),by
    intro d
    refine ⟨fun dc => ?_,And.left⟩
    obtain ⟨p,pb,dp⟩ := pr.1.2.2 _ dc
    exact ⟨dc,Insertion.proper Z dc,p,dp,pb⟩⟩
  have hc := (reg.1 _).mpr (Forest.full_open Z C S)
  have top' : ∀ d, M.mem d D → ent d C V := fun d hd =>
    (reg.2.2 _ _).mpr ⟨hd,hc,fun _ hd' => (((reg.1 _).mp hd).1 _ hd').1⟩
  obtain ⟨_,_,fu⟩ := pu.1
  obtain ⟨s,_,cs⟩ := fu.2.2 _ hc
  intro a x r t ax ar xt
  have hx := fu.input_mem_of_pairMember xt
  exact product_one Z hw (pg.2.1 _ _ ar).1 (pu.2.1 _ _ cs).1 (pu.2.1 _ _ xt).1
    ((pu.2.1 _ _ cs).2.2 top')
    (mix _ _ _ _ _ _ _ _ ax ar bc (BooleanZF.meet_of_le_l pairs alg.order hx hc (top' _ hx)) cs xt)

include reg alg pr base emb hw in
theoremₛ second_marginal (pg : Probability_d pairs w I J z g)
    (pu : Probability_d pairs w D V z u) (mix : RectangleLaw_d pairs w D V F h g u) :
    Marginal_d M h g u := by
  exact second_marginal_charge Z reg alg pr base emb hw pg (charge_of_price Z pu) mix

include ord step big reg alg pr coord base emb hw py names book rand old ck cl tab ff map
  ground data onto top src in
theoremₛ rectangle_probability (ps : Probability_d pairs w K H z σ) :
    ∃ u, Probability_d pairs w D V z u ∧ Marginal_d M F σ u ∧ Marginal_d M h g u ∧
      RectangleLaw_d pairs w D V F h g u := by
  obtain ⟨Q,rows⟩ := rect_rows Z data.1 K D V F h
  have can := random_rows Z ord step big reg alg pr coord base emb hw py names book rand old
    ck cl tab ff map ground data rows top
  obtain ⟨u,pu,first,law⟩ := integrate_quotes Z enum onto ord hw base src step.base top emb.1
    alg.toBoolean_d can ps
  have mix : RectangleLaw_d pairs w D V F h g u := by
    intro a x r Y y d s t ax ar yy m ys dt
    exact law _ _ _ _ _ _ yy ((rows _ _ _).mpr
      ⟨emb.1.function.input_mem_of_pairMember yy,a,x,y,ax,ar,yy,m⟩) (data.1.2.1 _ _ ar).1 ys dt
  exact ⟨u,pu,first,second_marginal Z reg alg pr base emb hw data.1 pu mix,mix⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
