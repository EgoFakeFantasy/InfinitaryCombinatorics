import Formalizations.UniversalNull.ChargeInjection
import Formalizations.UniversalNull.CoreSection
import Formalizations.UniversalNull.QuotedRows

/-! Disjoint random classes have literally disjoint representatives.
A single generic section tests all their ground presentations. -/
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

include hw rand old ground in
theoremₛ raw_disjoint (ai : M.mem a I) (ci : M.mem c I)
    (dis : BooleanZF.Meet_d pairs I J a c z) :
    ∃ X Y, Meas_d pairs w P X ∧ Meas_d pairs w P Y ∧
      Represents_d pairs w P N X a ∧ Represents_d pairs w P N Y c ∧
      ∀ x, M.mem x X → ¬ M.mem x Y := by
  obtain ⟨X,mx,xa⟩ := open_represents Z hw rand ((old.1 _).mp ai)
  obtain ⟨Y,my,yc⟩ := open_represents Z hw rand ((old.1 _).mp ci)
  have py := rand.2.1.1
  obtainₛ E,cut := ⟪x ∈ X | x ∈ Y⟫
  have nu : CantorMass.Null_d pairs w P E := by
    by_contra pos
    have ed := (rand.1 E).mpr ⟨measurable_inter Z hw py mx.1 my.1 cut,pos⟩
    apply old.2.1 E
    exact (ropen_meet_values_l zf old.1 old.2.2 ground.toBoolean_d ai ci dis E).mpr
      ⟨(xa E).mpr ⟨ed,almost_incl Z hw P fun _ h => ((cut _).mp h).1⟩,
       (yc E).mpr ⟨ed,almost_incl Z hw P fun _ h => ((cut _).mp h).2⟩⟩
  obtainₛ T,diff := ⟪x ∈ X | x ∉ Y⟫
  have xt : Almost_d pairs w P X T := by
    apply (almost_null Z mx.1.1 (A := E) ?_).mpr nu
    intro x
    rw [cut,diff]
    exact ⟨fun h => ⟨h.1,fun e => e.2 h.2⟩,fun h =>
      ⟨h.1,Classical.byContradiction fun e => h.2 ⟨h.1,e⟩⟩⟩
  have tx := almost_incl Z hw P (X := T) (Y := X) (fun x h => ((diff _).mp h).1)
  exact ⟨T,Y,meas_diff Z hw py mx.1 my.1 diff,my.1,fun U => (xa U).trans
    (and_congr_right fun _ => ⟨fun h => almost_trans Z hw py h xt,
      fun h => almost_trans Z hw py h tx⟩),yc,fun x h => ((diff _).mp h).2⟩

include ord step big reg gen va vt gb inj all chk hw py book vp rand ck cl tab ff map random nat in
theoremₛ core_view (ax : ent a x h) (mx : Meas_d pairs w P X) (xa : Represents_d pairs w P N X a)
    (core : Cores_d (Ext) (ι w) P' (ι L) (ι X) X') (s : (Ext).Domain) :
    hit x s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s X' := by
  have mx' := core_meas Z ez ι inj all hw py nat random.2.1.1 book core mx
  obtain_dep ⟨a',_,rep⟩ := event_of_meas ez nat random mx'
  have sec := core_section Z ord step big reg gen va vt gb ι inj all chk hw py book vp
    rand ck cl tab ff map random nat ax mx xa core rep
  exact (sec s).symm.trans (rep s)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
