import Formalizations.UniversalNull.SectionChoice
import Formalizations.UniversalNull.SectionMap

/-! For every old two-step event, select a first-stage name for a measurable representative of its actual section. Collection and choice give a single ground graph of the names. -/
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
variable (top : ∀ p, M.mem p B → ent p b R)
    (ev : PoolEval_d M B b W r) (vr : Qval_d M B R B Ω r r')
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {D₀ K₀ F₀ Q₀ G₀ R₀ z₀ σ τ U₀ : M.Domain}
variable (ng : Gname_d (M := M) B b G₀) (nr : Name_d M B r)
    (vy : Qval_d M B R B Ω G₀ Γ) {L' : (Ext).Domain}
    (vl : Qval_d M B R B Ω l L')

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SectionValue_d / sectionValue_m (X w P A Γ E Y) bound in M using I₀ :=
  ⟪CantorMass.meas_sat_l(w,P,X) ∧ ∃ y, rawSection_sat_l(Γ,E,Y,y) ∧
    RandomInput.represents_sat_l(w,P,A,X,y)⟫

variable (M : Structure.{u}) in
set_predicate RepresentativeName_d / representativeName_m (u Y B R b k t A G r) bound in M :=
  ⟪name_sat_l(B,u) ∧ ∃ y, check_sat_l(b,Y,y) ∧ force_all_anchor_sat_l[⟨sectionValue_m,sectionValue_m_freeClosed⟩]
    (rowₛ[u,k,t,A,G,r,y],B,R,B)⟫

include Z ord step big reg hw py names ck top ev nr ng onto in
theoremₛ representative_name (hy : M.mem Y D) : ∃ u, RepresentativeName_d M u Y B R b k t A G₀ r := by
  obtain_dep ⟨y,cy,ny,_⟩ := zf_check_l M zf step.base Y
  have nk := check_name_l M (check_range_l M zf) step.base ck
  let ρ : Env M 6 := ⟨Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons G₀ (Surface.sp_cons r (Surface.sp_cons y (Fin.elim0)))))),fun _ => B⟩
  have named : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases nk (Fin.cases names.2.2.1 (Fin.cases names.1 (Fin.cases ng.1 (Fin.cases nr (Fin.cases ny (fun i => i.elim0))))))
  obtain_dep ⟨u,nu,force⟩ := select_forced Z ord enum onto sectionValue_m sectionValue_m_freeClosed ρ named (by
    intro Ω gs η vals
    have nz := preserves_zfc_l ord Z gs
    obtain_dep ⟨p,gp⟩ := gs.inhabited
    have gb := gs.upward _ _ gp step.base (top _ (gs.proper _ gp).1)
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
    have trace := gname_value_l zf ord gs ng (vals 3) e chk
    obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
    have rnd := Prefix.read_full_random Z ord gs e hw py names inj full step.base gb (vals 2) vt (vals 1)
    have nat := (checked_law Z nz e inj full hw py).1
    obtain_dep ⟨K',H',z',fam,empty,order,_⟩ := ropen_completion_l (ZFC.models_zf_l nz) rnd.2.2.1
    have ro : Forest.Regular_d _ (η.bound 2) T' K' H' z' := ⟨fam,empty,order⟩
    obtain_dep ⟨U,fu,fib⟩ := section_map Z ord step big reg gs (vals 2) vt gb rnd.2.2.1 ro e inj full trace chk
    obtain_dep ⟨v,vk,yv⟩ := fu.2.2 _ ((image_member_l e inj full).mpr hy)
    obtain_dep ⟨X,sup,rep⟩ := open_represents nz nat rnd ((fam _).mp vk)
    have sectionY := (raw_section Z ord step reg gs e inj full trace chk ev (vals 4) hy v).mpr
      ((fib Y hy v).mp yv)
    have w' : η.bound 0 = e w := qval_unique_l (vals 0) (chk _ _ ck)
    have y' : η.bound 5 = e Y := qval_unique_l (vals 5) (chk _ _ cy)
    refine ⟨X,(sectionValue_sat_l (kpair_interpretation_l _ nz.1 (KP.exists_pair
      (ZF.modelsKP (ZFC.models_zf_l nz)))) nz.1 (η.push X)).mpr ?_⟩
    change SectionValue_d _ X (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 5)
    rw [w',y']
    exact ⟨sup.1,v,sectionY,rep⟩)
  exact ⟨u,nu,y,cy,force⟩

include Z ord step reg gen inj all chk vp va ck ev vr ng vy in
theoremₛ read_representative {X' : (Ext).Domain} (vu : Qval_d M B R B Ω u X')
    (hy : M.mem Y D) (code : RepresentativeName_d M u Y B R b k t A G₀ r) :
    Meas_d tar (ι w) P' X' ∧ ∃ y, (∀ s, (Ext).mem s y ↔ hit Y s) ∧
      RandomInput.Represents_d tar (ι w) P' A' X' y := by
  obtain_dep ⟨_,y,cy,force⟩ := code
  let ρ : Env M 7 := ⟨Surface.sp_cons u (Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons G₀ (Surface.sp_cons r (Surface.sp_cons y (Fin.elim0))))))),fun _ => B⟩
  let η : Env (Ext) 7 := ⟨Surface.sp_cons X' (Surface.sp_cons (ι w) (Surface.sp_cons P' (Surface.sp_cons A' (Surface.sp_cons Γ (Surface.sp_cons r' (Surface.sp_cons (ι Y) (Fin.elim0))))))),fun _ => Γ⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases (chk _ _ ck) (Fin.cases vp (Fin.cases va (Fin.cases vy (Fin.cases vr (Fin.cases (chk _ _ cy) (fun i => i.elim0)))))))
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨mx,y',raw,rep⟩ := (sectionValue_sat_l tar (ez).1 η).mp ((forcing_closed_truth_l zf ord gen
    sectionValue_m sectionValue_m_freeClosed ρ η vals).mp ⟨p,gp,force _ (gen.proper _ gp).1 (gen.proper _ gp).2⟩)
  have trace := gname_value_l zf ord gen ng vy ι chk
  exact ⟨mx,y',(raw_section Z ord step reg gen ι inj all trace chk ev vr hy y').mp raw,rep⟩

include Z ord step big reg hw py names ck top ev nr ng onto in
theoremₛ representative_names :
    ∃ Q U, fn U D Q ∧ ∀ Y u, ent Y u U → RepresentativeName_d M u Y B R b k t A G₀ r := by
  let ρ := ((((((((Definable.nilEnv w).push r).push G₀).push A).push t).push k).push b).push R).push B
  let φ : BinarySchema 8 := {code := closedₛ[representativeName_m_freeClosed] representativeName_m}
  have read Y u : φ.denote ρ Y u ↔ RepresentativeName_d M u Y B R b k t A G₀ r :=
    readₛ representativeName_sat_l M Z.1 ((ρ.push Y).push u)
  obtain_dep ⟨Q,U,ff,law⟩ := ZFC.collect_choice_l pairs Z φ ρ D (by
    intro Y hy
    obtain_dep ⟨u,good⟩ := representative_name Z ord step big reg hw py names ck top ev enum onto ng nr hy
    exact ⟨u,(read _ _).mpr good⟩)
  exact ⟨Q,U,ff,fun _ _ h => (read _ _).mp (law _ _ h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
