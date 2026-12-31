import Formalizations.UniversalNull.SectionDetection
import Formalizations.UniversalNull.CheckedBoolean

/-! Boolean equations descend from all first-stage section maps. The source need only be a Boolean algebra. -/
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
variable (fg : (Ext).IsSetFunctionFromTo tar G' (ι D) K')
    (fib : ∀ Y, M.mem Y D → ∀ y, Entry_d Ext (ι Y) y G' ↔ ∀ s, (Ext).mem s y ↔ hit Y s)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
variable (top : ∀ p, M.mem p B → ent p b R)
local_alias "extB" => extension_l M zf B R B
local_alias "inB" => Prefix.InFiber M Z B R
local_alias "kpB" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include ord step big reg alg hw py names ff onto in
theoremₛ hom_by_sections (src : BooleanZF.Boolean_d pairs I J o)
    (test : MatchesSections Z B R D V z I J o h) :
    BooleanZF.Bh_d pairs I J o D V z h := by
  refine ⟨ff,?_,?_,?_⟩
  · obtain_dep ⟨y,hy,oy⟩ := ff.2.2 _ src.bot_mem
    suffices y = z from this ▸ oy
    apply equal_by_sections Z ord step big reg alg hw py names enum onto hy alg.bot_mem
    intro Ω gs s
    obtain_dep ⟨nz,e,K,H,a,F,G,inj,full,_,hf,hg,read,link⟩ := test Ω gs
    exact ((read y hy a).mp (link _ _ oy _ hg.zero) s).symm.trans ((read z alg.bot_mem a).mp hf.zero s)
  · intro X Y U x y u xx yy uu m
    have hx := ff.output_mem_of_pairMember xx
    have hy := ff.output_mem_of_pairMember yy
    have hu := ff.output_mem_of_pairMember uu
    obtain_dep ⟨d,md⟩ := alg.meet _ _ hx hy
    suffices u = d from this.symm ▸ md
    apply equal_by_sections Z ord step big reg alg hw py names enum onto hu md.1
    intro Ω gs s
    obtain_dep ⟨nz,e,K,H,a,F,G,inj,full,ba,hf,hg,read,link⟩ := test Ω gs
    obtain_dep ⟨i,_,xi⟩ := hg.function.2.2 _ ((image_member_l e inj full).mpr (ff.input_mem_of_pairMember xx))
    obtain_dep ⟨j,_,yj⟩ := hg.function.2.2 _ ((image_member_l e inj full).mpr (ff.input_mem_of_pairMember yy))
    obtain_dep ⟨k,_,uk⟩ := hg.function.2.2 _ ((image_member_l e inj full).mpr m.1)
    obtain_dep ⟨l,_,dl⟩ := hf.function.2.2 _ ((image_member_l e inj full).mpr md.1)
    have mk := hg.meet _ _ _ _ _ _ xi yj uk (checked_meet Z nz e inj full m)
    have ml := hf.meet _ _ _ _ _ _ (link _ _ xx _ xi) (link _ _ yy _ yj) dl (checked_meet Z nz e inj full md)
    have eq := mk.unique_l (kpB nz) ba.order ml
    exact ((read u hu k).mp (link _ _ uu _ uk) s).symm.trans ((read d md.1 k).mp (eq.symm ▸ dl) s)
  intro X Y x y xx yy n
  have hx := ff.output_mem_of_pairMember xx
  have hy := ff.output_mem_of_pairMember yy
  obtain_dep ⟨d,nd⟩ := alg.imp _ _ hx alg.bot_mem
  suffices y = d from this.symm ▸ nd
  apply equal_by_sections Z ord step big reg alg hw py names enum onto hy nd.1
  intro Ω gs s
  obtain_dep ⟨nz,e,K,H,a,F,G,inj,full,ba,hf,hg,read,link⟩ := test Ω gs
  obtain_dep ⟨i,_,xi⟩ := hg.function.2.2 _ ((image_member_l e inj full).mpr (ff.input_mem_of_pairMember xx))
  obtain_dep ⟨j,_,yj⟩ := hg.function.2.2 _ ((image_member_l e inj full).mpr n.1)
  obtain_dep ⟨l,_,dl⟩ := hf.function.2.2 _ ((image_member_l e inj full).mpr nd.1)
  have nj := hg.neg _ _ _ _ xi yj ((transfer_imp Z nz e inj full).mp n)
  have nl := hf.neg _ _ _ _ (link _ _ xx _ xi) dl ((transfer_imp Z nz e inj full).mp nd)
  have eq := nj.unique_l (kpB nz) ba.order nl
  exact ((read y hy j).mp (link _ _ yy _ yj) s).symm.trans ((read d nd.1 j).mp (eq.symm ▸ dl) s)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
