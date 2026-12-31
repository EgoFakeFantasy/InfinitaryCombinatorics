import Formalizations.UniversalNull.CoreBridge
import Formalizations.UniversalNull.SectionJoin

/-! In each first-stage extension, taking the actual section defines a Boolean homomorphism on the whole checked two-step algebra. -/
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

include ord step big reg alg gen va vt gb oa ro ba inj all hw nat fg fib in
theoremₛ section_boolean : BooleanZF.Bh_d tar (ι D) (ι V) (ι z) K' H' z' G' := by
  have zero : ∀ s, (Ext).mem s z' ↔ hit z s := by
    intro s
    refine ⟨fun h => (ro.2.1 _ h).elim,?_⟩
    rintro ⟨x,_,_,xz,_⟩
    exact (reg.2.1 _ xz).elim
  refine ⟨fg,(fib z alg.bot_mem z').mpr zero,?_,?_⟩
  · intro x y a u v d xu yv ad m
    obtain_dep ⟨X,hx,rfl⟩ := (all _ _).mp (fg.input_mem_of_pairMember xu)
    obtain_dep ⟨Y,hy,rfl⟩ := (all _ _).mp (fg.input_mem_of_pairMember yv)
    obtain_dep ⟨L,hl,rfl⟩ := (all _ _).mp (fg.input_mem_of_pairMember ad)
    exact section_meet Z ord step big reg alg gen va vt oa ro ba hx hy
      ((fib X hx _).mp xu) ((fib Y hy _).mp yv)
      (fg.output_mem_of_pairMember xu) (fg.output_mem_of_pairMember yv) ((fib L hl _).mp ad)
      (reflect_meet Z ez ι inj all m)
  intro x y u v xu yv neg
  obtain_dep ⟨X,hx,rfl⟩ := (all _ _).mp (fg.input_mem_of_pairMember xu)
  obtain_dep ⟨Y,hy,rfl⟩ := (all _ _).mp (fg.input_mem_of_pairMember yv)
  have n := (transfer_imp Z ez ι inj all).mpr neg
  have hc := (reg.1 _).mpr (full_open Z C S)
  have roof E (he : M.mem E D) := (reg.2.2 _ _).mpr
    ⟨he,hc,fun _ h => (((reg.1 _).mp he).1 _ h).1⟩
  obtain_dep ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d hc hx n
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs alg.order hx hc (roof _ hx)))
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs alg.order hy hc (roof _ hy)))
  have hu := fg.output_mem_of_pairMember xu
  have hv := fg.output_mem_of_pairMember yv
  have uc := (fib X hx _).mp xu
  have vc := (fib Y hy _).mp yv
  have apart := section_meet Z ord step big reg alg gen va vt oa ro ba hx hy uc vc hu hv zero dis
  have top : ∀ s, (Ext).mem s A' ↔ hit C s := two_step_fiber_l ord zf gen step gb va
  have ha := (ro.1 _).mpr (full_open ez A' T')
  have cover := section_join Z ord step big reg alg gen va vt gb ro hx hy uc vc hu hv ha top join
  obtain_dep ⟨d,other⟩ := ba.imp _ _ hu ba.bot_mem
  have vd := (other.adjoint_l tar ba.order hv (BooleanZF.meet_comm_d tar apart)).mpr
    (ba.order.refl _ ba.bot_mem)
  have dv : Entry_d Ext d v H' := by
    apply states_test ez nat ba.toBoolean_d other.1 hv
    intro U st du
    have one := st.2.1 _ du _ ha ((ro.2.2 _ _).mpr
      ⟨other.1,ha,fun _ h => (((ro.1 _).mp other.1).1 _ h).1⟩)
    have alt := (state_join ez ((boolean_iff ez).mpr ba.toBoolean_d).1 st hu hv cover).mp one
    exact alt.resolve_left ((st.2.2.2 _ hu _ other).mp du)
  exact (ba.order.antisymm _ _ other.1 hv dv vd) ▸ other

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
