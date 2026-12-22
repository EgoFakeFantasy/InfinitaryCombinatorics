import Formalizations.UniversalNull.ActualName

/-! Read the random section and its price from a forced table, for every old event. -/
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

include Z ord step reg gen inj all chk vp va vt in
theoremₛ read_actual_data (nu : ActualName_d M w B R b W t A T D F z V K Q u)
    (vu : Qval_d M B R B Ω u u') :
    (∃ Γ, (∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x) ∧
      PayLaw_d tar (ι w) (ι D) (ι V) (ι z) (ι F) Γ u') ∧
    ∃ K H a g, Forest.Regular_d (Ext) A' T' K H a ∧ BooleanZF.Cba_d tar K H a ∧
      CellPrice_d tar (ι w) P' A' K H a g ∧ ∀ Y, M.mem Y D → ∃ y, (Ext).mem y K ∧
      (∀ s, (Ext).mem s y ↔ hit Y s) ∧ ∀ q, Payoff_d tar (ι w) u' (ι Y) q ↔ Entry_d (Ext) y q g := by
  obtain_dep ⟨_,G,r,k,d,f,a,v,h,q,ng,ev,ck,cd,cf,ca,cv,ch,cq,force⟩ := nu
  have nr : Name_d M B r := by
    obtain ⟨_,_,_,n⟩ := ev
    exact n.1
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
  obtain_dep ⟨e,vr⟩ := name_value_l (R := R) (z := B) (U := Ω) nr
  let ρ : Env M 13 := ⟨Surface.sp_cons u (Surface.sp_cons G (Surface.sp_cons r (Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons d (Surface.sp_cons f (Surface.sp_cons a (Surface.sp_cons v (Surface.sp_cons h (Surface.sp_cons q (Fin.elim0))))))))))))),fun _ => B⟩
  let η : Env (Ext) 13 := ⟨Surface.sp_cons u' (Surface.sp_cons Γ (Surface.sp_cons e (Surface.sp_cons (ι w) (Surface.sp_cons P' (Surface.sp_cons A' (Surface.sp_cons T' (Surface.sp_cons (ι D) (Surface.sp_cons (ι F) (Surface.sp_cons (ι z) (Surface.sp_cons (ι V) (Surface.sp_cons (ι K) (Surface.sp_cons (ι Q) (Fin.elim0))))))))))))),fun _ => Γ⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vg (Fin.cases vr (Fin.cases (chk _ _ ck) (Fin.cases vp (Fin.cases va (Fin.cases vt (Fin.cases (chk _ _ cd) (Fin.cases (chk _ _ cf) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cv) (Fin.cases (chk _ _ ch) (Fin.cases (chk _ _ cq) (fun i => i.elim0)))))))))))))
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have quotes := (exactQuotes_sat_l tar (ZFC.models_zf_l ez) (ez).1 η).mp ((forcing_closed_truth_l zf ord gen
    exactQuotes_m exactQuotes_m_freeClosed ρ η vals).mp ⟨p,gp,force _ (gen.proper _ gp).1 (gen.proper _ gp).2⟩)
  have trace := gname_value_l zf ord gen ng vg ι chk
  obtain_dep ⟨L,H,o,g,regular,alg,data,pay⟩ := quotes.1
  refine ⟨⟨Γ,trace,quotes.2.1⟩,L,H,o,g,regular,alg,data,?_⟩
  intro Y hy
  obtain_dep ⟨y,ym,raw,eq⟩ := pay _ ((member).mpr hy)
  exact ⟨y,ym,(raw_section Z ord step reg gen ι inj all trace chk ev vr hy y).mp raw,eq⟩

include Z ord step reg gen inj all chk vp va vt in
theoremₛ read_actual_view (nu : ActualName_d M w B R b W t A T D F z V K Q u)
    (vu : Qval_d M B R B Ω u u') :
    (∃ Γ, (∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x) ∧
      PayLaw_d tar (ι w) (ι D) (ι V) (ι z) (ι F) Γ u') ∧
    ∀ Y, M.mem Y D → ∃ K H a g y, Forest.Regular_d (Ext) A' T' K H a ∧ BooleanZF.Cba_d tar K H a ∧
      CellPrice_d tar (ι w) P' A' K H a g ∧ (Ext).mem y K ∧
      (∀ s, (Ext).mem s y ↔ hit Y s) ∧ ∀ q, Payoff_d tar (ι w) u' (ι Y) q ↔ Entry_d (Ext) y q g := by
  obtain_dep ⟨law,L,H,o,g,regular,alg,data,pay⟩ :=
    read_actual_data Z ord step reg gen va vt ι inj all chk vp nu vu
  refine ⟨law,?_⟩
  intro Y hy
  obtain_dep ⟨y,ym,raw,eq⟩ := pay Y hy
  exact ⟨L,H,o,g,y,regular,alg,data,ym,raw,eq⟩

include Z ord step reg gen inj all chk vp va vt in
theoremₛ read_actual_name (nu : ActualName_d M w B R b W t A T D F z V K Q u)
    (vu : Qval_d M B R B Ω u u') (hy : M.mem Y D) :
    ∃ K H a g y, Forest.Regular_d (Ext) A' T' K H a ∧ BooleanZF.Cba_d tar K H a ∧
      CellPrice_d tar (ι w) P' A' K H a g ∧ (Ext).mem y K ∧
      (∀ s, (Ext).mem s y ↔ hit Y s) ∧ ∀ q, Payoff_d tar (ι w) u' (ι Y) q ↔ Entry_d (Ext) y q g := by
  exact (read_actual_view Z ord step reg gen va vt ι inj all chk vp nu vu).2 Y hy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
