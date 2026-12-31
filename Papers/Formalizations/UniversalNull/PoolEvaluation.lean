import YesMetaZFC.Model.Forcing.Proper.Generic.Evaluation
import Formalizations.UniversalNull.ExhaustiveProbability
import Formalizations.UniversalNull.CoreTable
import Formalizations.UniversalNull.QuotedRows

/-! A single evaluation name for the whole second-coordinate pool. Its graph recovers each actual random section, including those with no fixed ground value. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth RandomInput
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

section
variable (M : Structure.{u})
set_predicate PoolEval_d / poolEval_m (B b W r) in M :=
  ⟪∃ X, (∀ q, q ∈ X ↔ ∃ s ∈ W, ng_pair_sat_l(B,b,s,q)) ∧
     (∀ q ∈ X, name_sat_l(B,q)) ∧ ng_name_sat_l(B,X,r)⟫

set_predicate RawSection_d / rawSection_m (Γ E Y y) in M :=
  ⟪∀ s, s ∈ y ↔ ∃ u ∈ Y, ∃ p ∈ Γ, ∃ t, kpair_sat_l(u,p,t) ∧ entry_sat_l(t,s,E)⟫

end

include Z step in
theoremₛ pool_eval : ∃ r, PoolEval_d M B b W r ∧ Name_d M B r := by
  obtain_dep ⟨X,row,nx⟩ := ng_pair_family_l M zf step.base
    (fun s hs => (show Name_d M B s from ⟨W,hs,step.closed⟩))
  obtain_dep ⟨r,nr⟩ := ng_name_exists_l M zf B X
  exact ⟨r,⟨X,row,nx,nr⟩,nr.1⟩

variable (ev : PoolEval_d M B b W r) (vr : Qval_d M B R B Ω r r')

include ord step gen inj chk ev vr in
theoremₛ read_pool (s : M.Domain) (y : (Ext).Domain) :
    Entry_d Ext (ι s) y r' ↔ M.mem s W ∧ Qval_d M B R B Ω s y := by
  obtain_dep ⟨X,row,nx,nr⟩ := ev
  constructor
  · rintro ⟨p,key,hp⟩
    obtain_dep ⟨q,hq,qp⟩ := (ng_value_l ord zf gen nr vr _).mp hp
    obtain_dep ⟨a,ha,v,cv,kv⟩ := (row q).mp hq
    obtain_dep ⟨d,vd⟩ := name_value_l (R := R) (z := B) (U := Ω)
      (show Name_d M B a from ⟨W,ha,step.closed⟩)
    obtain ⟨ea,ed⟩ := kpair_injective_l Ext (nkpair_val_l ord zf gen kv (chk _ _ cv) vd qp) key
    exact ⟨inj ea ▸ ha,inj ea ▸ ed ▸ vd⟩
  rintro ⟨hs,vs⟩
  obtain_dep ⟨v,cv,_,_⟩ := zf_check_l M zf step.base s
  obtain_dep ⟨q,kv⟩ := nkpair_l M zf B v s
  have hq := (row q).mpr ⟨s,hs,v,cv,kv⟩
  obtain_dep ⟨p,qp⟩ := name_value_l (R := R) (z := B) (U := Ω) (nx q hq)
  exact ⟨p,nkpair_val_l ord zf gen kv (chk _ _ cv) vs qp,(ng_value_l ord zf gen nr vr _).mpr ⟨q,hq,qp⟩⟩

include ord step reg gen inj all read chk ev vr in
theoremₛ raw_section (hy : M.mem Y D) (y : (Ext).Domain) :
    RawSection_d Ext Γ r' (ι Y) y ↔ ∀ s, (Ext).mem s y ↔ hit Y s := by
  have same s : (∃ u, (Ext).mem u (ι Y) ∧ ∃ p, (Ext).mem p Γ ∧
      ∃ t, KPair_d Ext u p t ∧ Entry_d Ext t s r') ↔ hit Y s := by
    constructor
    · rintro ⟨u,hu,p,hp,t,key,e⟩
      obtain_dep ⟨c,cy,rfl⟩ := (all _ _).mp hu
      obtain_dep ⟨i,a,ca,rfl,rfl⟩ := image_kpair_pull_l kp (ez).1 ι inj all key
      obtain_dep ⟨j,gj,ji⟩ := (read _).mp hp
      exact ⟨c,i,a,cy,inj ji ▸ gj,ca,((read_pool Z ord step gen ι inj chk ev vr a s).mp e).2⟩
    rintro ⟨c,p,a,cy,gp,ca,va⟩
    have aw := ((two_step_mem_l step ca).mp (((reg.1 _).mp hy).1 _ cy).1).1
    exact ⟨ι c,(all _ _).mpr ⟨c,cy,rfl⟩,ι p,(read _).mpr ⟨p,gp,rfl⟩,ι a,image_kpair_l ι all ca,
      (read_pool Z ord step gen ι inj chk ev vr a s).mpr ⟨aw,va⟩⟩
  exact ⟨fun h s => (h s).trans (same s),fun h s => (h s).trans (same s).symm⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
