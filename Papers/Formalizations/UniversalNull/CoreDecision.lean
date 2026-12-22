import Formalizations.UniversalNull.CoreViews

/-! Detect a failure of an order comparison on one genuine positive
section. The generic is only used to test the chosen condition. -/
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
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (rows : RectRows_d pairs K D V F h g Q)
    (data' : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)

include ord step big reg hw py names book rand ck cl tab ff map onto in
theoremₛ view_at (hd : M.mem d C) :
    ∃ (N₁ : Structure.{u}) (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
      (P' A' T' s' : N₁.Domain),
      let π := kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
      Function.Injective e ∧ (∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v) ∧
      N₁.IsOmega (e w) ∧ Full_d π (e w) P' A' T' ∧ N₁.mem s' A' ∧
      ∀ a x X X', ent a x h → Meas_d pairs w P X → Represents_d pairs w P N X a →
        Cores_d N₁ (e w) P' (e L) (e X) X' →
        (M.mem d x → Almost_d π (e w) P' s' X') ∧
        (Prefix.AvoidsEvent_d M S x d → ¬ Almost_d π (e w) P' s' X') := by
  obtain_dep ⟨p,s,dp,sw,hp,_⟩ := (step.conditions d).mp hd
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := gen.upward _ _ gp step.base hp.2.2
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gb
  have nz := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨d,p,s,hd,gp,dp,vs⟩
  have random := Prefix.read_full_random Z ord gen e hw py names inj full step.base gb va vt vp
  have nat := (checked_law Z nz e inj full hw py).1
  refine ⟨_,nz,e,P',A',T',s',inj,full,nat,random,hs,?_⟩
  intro a x X X' ax mx xa core
  have view := core_view Z ord step big reg gen va vt gb e inj full chk hw py book vp
    rand ck cl tab ff map random nat ax mx xa core s'
  refine ⟨fun dx => (view.mp ⟨d,p,s,dx,gp,dp,vs⟩).2,?_⟩
  intro no yes
  have oa := random.2.2.1
  exact Prefix.no_fiber_overlap Z ord step big reg gen va vt (ff.output_mem_of_pairMember ax)
    hd dp gp vs no (view.mpr ⟨hs,yes⟩) ⟨s',below_refl_l oa hs (proper nz hs),oa.refl _ hs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
