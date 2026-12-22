import Formalizations.UniversalNull.CellDecision
import Formalizations.UniversalNull.ColumnAction
import Formalizations.UniversalNull.ProductFixed

/-! Each rejected condition is covered by a rectangle from the fixed columns and clopen events. The rejected conditions are dense in each such rectangle. -/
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
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)

open Compression
variable {Φ Ψ Λ Z₀ Z₁ z₀ : M.Domain}
    (ck : Check_d M b w k) (hy : M.mem Y D)
local_alias "rejects" => fun u p => ¬ HasMajority_d M B R b w Y u p
local_alias "sl" => fun u x => Slot_d M B R b A t k u C x
local_alias "bad" => fun u x => RejectedStep_d M w P B R b A t k C S Y u x
variable (base : BooleanZF.Cba_d pairs K L z₀)
    (act : Action_d pairs K L G E) (part : PositivePart_d M K L z₀ B R)
    (idle : IdleFibre_d pairs P B R b A T H)
    (new : IdleGroup_d pairs B R b C H D V G F Ψ)
    (fixed : Action_d pairs D V F Q)
    (col : ColumnMap_d pairs K L z₀ D V z f j)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (ev : Evaluates_d M w P B R b A C D k Λ)
    (events : ∀ u, Clopen_d M w P u → ∃ i, M.mem i D ∧ ent u i Λ)
    (old : Old_d pairs D V z N)
    (cols : ∀ p X, M.mem p B → M.mem p E → ent p X j → M.mem X N)
    (cells : ∀ u X, ent u X Λ → M.mem X N)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RejectedBlock_d / rejectedBlock_m (w P B R b A t k C S Y U E j D V X) in M using I₀ :=
  ⟪∃ p ∈ B, p ∈ E ∧ ∃ I, dyadicBox_sat_l(w,P,I) ∧ I ⊆ U ∧
    ¬ hasMajority_sat_l(B,R,b,w,Y,I,p) ∧ ∃ a h i, entry_sat_l(p,a,j) ∧
      slot_sat_l(B,R,b,A,t,k,I,C,h) ∧ i ∈ D ∧ rpr_sat_l(C,S,C,h,i) ∧
      BooleanZF.meet_sat_d(D,V,a,i,X)⟫

local_alias "block" => RejectedBlock_d pairs w P B R b A t k C S Y U E j D V

include Z hw py enum onto ord top names step reg ev events in
theoremₛ slot_column (box : DyadicBox_d M w P I) (slot : sl I h) :
    ∃ i, M.mem i D ∧ ent I i Λ ∧ Rpr_d C S C h i := by
  obtain_dep ⟨i,hi,ii⟩ := events I (box_clopen box)
  obtain_dep ⟨_,u,cu,event⟩ := (ev.2 _ _).mp ii
  obtain_dep ⟨_,s,_,hs,_⟩ := slot.2
  have sp := spans_of_slot Z ord top names ev.1 slot hs step.base
  exact ⟨i,hi,ii,span_event Z hw py ord top names step enum onto ev.1 cu hs slot.1 sp reg event⟩

include hw py enum onto ord top names step reg ev events old cols cells in
theoremₛ block_old (bl : block X) : M.mem X N := by
  obtain_dep ⟨p,hp,pe,I,box,_,_,a,h,i,pa,slot,_,hi,meet⟩ := bl
  obtain_dep ⟨l,_,il,hl⟩ := slot_column Z hw py enum onto ord top names step reg ev events box slot
  exact old.2.2.1 a (cols _ _ hp pe pa) i (hl.unique_l zf hi ▸ cells I l il) X meet

include hw py enum onto ord top names pool step reg alg base act part idle new fixed
  col proj ev events in
theoremₛ rejected_block (inv : M.mem Y Q) (hx : M.mem x C) (reject : bad U x) :
    ∃ X, block X ∧ M.mem x X := by
  obtain_dep ⟨q,s,xq,I,box,iu,no,h,slot,xh⟩ := reject
  have hq := ((two_step_mem_l step xq).mp hx).2.1.1
  obtain_dep ⟨p,hp,pe,qp,np⟩ := fixed_rejection Z hw py enum onto ord top names pool step reg
    base act part idle new fixed inv (box_clopen box) hq no
  obtain_dep ⟨a,ha,pa⟩ := col.1.1.2.2 p ((part.1 _).mp hp).1
  obtain_dep ⟨i,hi,_,pr⟩ := slot_column Z hw py enum onto ord top names step reg ev events box slot
  obtain_dep ⟨X,meet⟩ := alg.meet _ _ ha hi
  have xa := (col.2.2.2 _ _ pa _ _ ((proj _ _).mpr ⟨hx,s,xq⟩)).mpr (((part.2 _ _).mp qp).2.2)
  have xi := pr.1.2.1 h x slot.1 ⟨hx,Insertion.proper Z hx,xh⟩ pr.2.1
  exact ⟨X,⟨p,hp,pe,I,box,iu,np,a,h,i,pa,slot,hi,pr,meet⟩,
    (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d ha hi meet _).mpr ⟨xa,xi⟩⟩

include ord step big reg alg part col proj in
theoremₛ block_dense (bl : block X) (xx : M.mem x X) :
    ∃ y, Below_d M C S C y x ∧ bad U y := by
  obtain_dep ⟨p,hp,_,I,box,iu,no,a,h,i,pa,slot,hi,pr,meet⟩ := bl
  have ha := col.1.1.output_mem_of_pairMember pa
  obtain ⟨xa,xi⟩ := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d ha hi meet _).mp xx
  have hx := pr.1.1 x xi
  obtain_dep ⟨y,yx,yh⟩ := pr.dense_l zf big xi x (below_refl_l big hx.1 hx.2)
  obtain_dep ⟨q,s,yq,_,hq,_⟩ := (step.conditions y).mp yx.1
  have ya := ((reg.1 _).mp ha).2.1 _ _ hx.1 yx xa
  have qp := (col.2.2.2 _ _ pa _ _ ((proj _ _).mpr ⟨yx.1,s,yq⟩)).mp ya
  exact ⟨y,yx,q,s,yq,I,box,iu,
    rejection_down ord hp hq.1 ((part.2 _ _).mpr ⟨hq.1,hp,qp⟩) no,h,slot,yh⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
