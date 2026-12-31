import Formalizations.UniversalNull.QuotedRows
import Formalizations.UniversalNull.SectionLaw
import Formalizations.UniversalNull.CoreSection

/-! The same first-stage name can price all mixed rectangles. No
generic-dependent choice is made in the ground list of requirements. -/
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

include ord step big reg alg pr coord base emb gen va vt gb in
theoremₛ section_mask (hx : M.mem x D) (yy : ent Y y F) (m : BooleanZF.Meet_d pairs D V x y d)
    (v : (Ext).Domain) : hit d v ↔ hit x v ∧ ∃ p, Ω p ∧ M.mem p Y := by
  have inter := ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d hx
    (emb.1.function.output_mem_of_pairMember yy) m
  constructor
  · rintro ⟨u,p,s,ud,gp,up,vs⟩
    obtain ⟨ux,uy⟩ := (inter _).mp ud
    exact ⟨⟨u,p,s,ux,gp,up,vs⟩,((section_base Z ord step big pr coord base emb gen va vt gb yy _).mp
      ⟨u,p,s,uy,gp,up,vs⟩).2⟩
  rintro ⟨⟨u,p,s,ux,gp,up,vs⟩,q,gq,qy⟩
  have op := (reg.1 _).mp hx
  have uc := (op.1 _ ux).1
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed _ _ gp gq
  have hr := gen.proper _ gr
  obtain_dep ⟨j,jr,ju⟩ := two_step_lift_l ord zf step big (qval_name_l vt) uc up
    (r := r) ⟨hr.1,hr.2,rp⟩
  obtain ⟨yk,pull⟩ := (emb.2.1 _ _).mp yy
  have ry := ((base.1 _).mp yk).2.1 q r (gen.proper _ gq).1 ⟨hr.1,hr.2,rq⟩ qy
  have jy := (read_pull Z pr pull ((coord _ _).mpr ⟨ju.1,s,jr⟩)).mpr ry
  exact ⟨j,r,s,(inter _).mpr ⟨op.2.1 _ _ uc ju ux,jy⟩,gr,jr,vs⟩

include ord step big reg alg pr coord base emb gen va vt gb ro ba inj all read chk hw py book vp
  rand old ck cl tab ff map random nat ground data rows data' in
theoremₛ section_prices_exact :
    ∃ u, (∀ Y, M.mem Y D → ∀ y, (∀ s, (Ext).mem s y ↔ hit Y s) →
        ∀ r, Payoff_d tar (ι w) u (ι Y) r ↔ Entry_d Ext y r g') ∧
      QuotedLaw_d tar u Γ (ι F) (ι z) (ι V) (ι D) (ι K) (ι w) (ι Q) := by
  obtain_dep ⟨u,law,pay⟩ := section_law Z ord step big reg alg pr coord base emb gen va vt gb
    random.2.2.1 ro ba ι inj all read chk data'.1
  refine ⟨u,pay,law.1,law.2,?_⟩
  intro U d' r' s' q paid
  obtain_dep ⟨Y,d,r,req,rfl,rfl,rfl⟩ := pull_quote Z ez ι inj all q
  obtain_dep ⟨_,a,x,y,ax,ar,yy,m⟩ := (rows _ _ _).mp req
  have mask := section_mask Z ord step big reg alg pr coord base emb gen va vt gb
    (ff.output_mem_of_pairMember ax) yy m
  have tr := trace_hit ι read inj all Y
  constructor
  · intro yes
    have pos := tr.mp yes
    obtain_dep ⟨X,sup,xa⟩ := open_represents Z hw rand ((old.1 _).mp (ff.input_mem_of_pairMember ax))
    obtain_dep ⟨X',core⟩ := cores ez (ι w) P' (ι L) (ι X)
    have mx' := core_meas Z ez ι inj all hw py nat random.2.1.1 book core sup.1
    obtain_dep ⟨a',_,rep⟩ := event_of_meas ez nat random mx'
    have sec := core_section Z ord step big reg gen va vt gb ι inj all chk hw py book vp
      rand ck cl tab ff map random nat ax sup.1 xa core rep
    have hd : ∀ v, (Ext).mem v a' ↔ hit d v :=
      fun v => (sec v).trans (Iff.trans (and_iff_left pos).symm (mask v).symm)
    exact core_price Z ez ι inj all hw py nat random.2.1.1 rand old ground data random ro ba data'
      book sup.1 core xa rep ar ((pay _ m.1 _ hd _).mp paid)
  intro no
  have hd : ∀ v, (Ext).mem v z' ↔ hit d v := fun v =>
    ⟨fun h => (ro.2.1 _ h).elim,fun h => (no (tr.mpr ((mask _).mp h).2)).elim⟩
  exact (data'.1.2.1 _ _ ((pay _ m.1 _ hd _).mp paid)).2.1 rfl

include ord step big reg alg pr coord base emb gen va vt gb ro ba inj all read chk hw py book vp
  rand old ck cl tab ff map random nat ground data rows data' in
theoremₛ section_prices :
    ∃ u, QuotedLaw_d tar u Γ (ι F) (ι z) (ι V) (ι D) (ι K) (ι w) (ι Q) := by
  obtain_dep ⟨u,_,law⟩ := section_prices_exact Z ord step big reg alg pr coord base emb gen va vt gb
    ro ba ι inj all read chk hw py book vp rand old ck cl tab ff map random nat ground data rows data'
  exact ⟨u,law⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
