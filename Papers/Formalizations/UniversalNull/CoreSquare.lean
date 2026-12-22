import Formalizations.UniversalNull.CoreComposition
import Formalizations.UniversalNull.SectionPrices

/-! The sections of the constant random factor are exactly the images of its closed representatives. -/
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

include ord step big reg gen va vt gb inj all chk hw py book vp rand old ck cl tab ff map random nat in
theoremₛ image_section (ax : ent a x h) :
    ∃ y, CoreImage Z ez ι w P N L P' A' a y ∧ ∀ s, (Ext).mem s y ↔ hit x s := by
  obtain_dep ⟨X,mx,xa⟩ := open_represents Z hw rand ((old.1 _).mp (ff.input_mem_of_pairMember ax))
  obtain_dep ⟨X',cx⟩ := cores ez (ι w) P' (ι L) (ι X)
  have meas := core_meas Z ez ι inj all hw py nat random.2.1.1 book cx mx.1
  obtain_dep ⟨y,_,rep⟩ := event_of_meas ez nat random meas
  exact ⟨y,⟨X,X',mx.1,xa,cx,rep⟩,core_section Z ord step big reg gen va vt gb ι inj all chk hw py
    book vp rand ck cl tab ff map random nat ax mx.1 xa cx rep⟩

include Z hw py book rand in
theoremₛ core_image_unique {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (e : M.Domain → N₂.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N₂.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {P₂ A₂ T₂ x₂ y₂ : N₂.Domain} (nat₂ : N₂.IsOmega (e w))
    (rnd₂ : Full_d (kpair_interpretation_l N₂ Z₂.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z₂))))
      (e w) P₂ A₂ T₂)
    (first : CoreImage Z Z₂ e w P N L P₂ A₂ a x₂)
    (second : CoreImage Z Z₂ e w P N L P₂ A₂ a y₂) : x₂ = y₂ := by
  apply Z₂.1.eq_of_same_members
  intro v
  exact ⟨lifted_order Z Z₂ e ei ef hw py nat₂ rnd₂.2.1.1 rand rnd₂ book first second (fun _ h => h) v,
    lifted_order Z Z₂ e ei ef hw py nat₂ rnd₂.2.1.1 rand rnd₂ book second first (fun _ h => h) v⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
