import Formalizations.UniversalNull.RepresentativeNames
import Formalizations.UniversalNull.SectionDensity

/-! Realize an entire family of varying measurable representatives in a full random step. Both the code and the book of closed sets are allowed to be first-stage names. -/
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
variable (fu : fn U I Q) {Z' : (Ext).Domain}
    (vu : Qval_d M B R B Ω u u') (vx : Qval_d M B R B Ω v v')
    (core : Cores_d Ext (ι w) P' L' u' X')
    (meas : Meas_d tar (ι w) P' X')
    (rep : RandomInput.Represents_d tar (ι w) P' A' X' Y')

variable (M : Structure.{u}) in
set_predicate Varying_d / varying_m (I U B R k t l C G) in M :=
  ⟪∀ a x, entry_sat_l(a,x,G) ↔ a ∈ I ∧ x ∈ C ∧ ∃ p s u, kpair_sat_l(x,p,s) ∧
    entry_sat_l(a,u,U) ∧ coreRect_sat_l(B,R,k,t,l,u,p,s)⟫

include Z in
theoremₛ varying_occurrence (I U B R k t l C : M.Domain) :
    ∃ G, Varying_d M I U B R k t l C G := by
  obtainₛ E,un := ⟪I ∪ C⟫
  obtainₛ G,graph,rel := ⟪a,x ∈ E | a ∈ I ∧ x ∈ C ∧ ∃ p s u, kpair_sat_l(x,p,s) ∧
    entry_sat_l(a,u,U) ∧ coreRect_sat_l(B,R,k,t,l,u,p,s)⟫ using pairs
  exact ⟨G,fun a x => (rel a x).trans ⟨fun h => h.2.2,fun h =>
    ⟨(un _).mpr (.inl h.1),(un _).mpr (.inr h.2.1),h⟩⟩⟩

variable (varied : Varying_d M I U B R k t l C G)
    (code : ent a u U)
include ord step gen va vt gb chk vp ck vl fu vu core rep varied code random nat in
theoremₛ below_varying (occ : ent a x G) (dx : Below_d M C S C d x) (dv : KPair_d M d r v)
    (gr : Ω r) (value : Qval_d M B R B Ω v v') : (Ext).mem v' Y' := by
  obtain_dep ⟨_,xc,p,s,j,xp,aj,rect⟩ := (varied _ _).mp occ
  obtain rfl := fu.1.2 _ _ _ aj code
  obtain ⟨rp,rel⟩ := (two_step_le_l step dx.1 xc dv xp).mp dx.2.2
  have gp := gen.upward r p gr ((two_step_mem_l step xp).mp xc).2.1.1 rp.2.2
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp xc).1,step.closed⟩
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  obtain_dep ⟨Q',qc,yq⟩ := (core_rect_truth Z ord gen (chk _ _ ck) vp vl vu vy).mp ⟨p,gp,rect⟩
  have eq : Q' = X' := (ez).1.eq_of_same_members _ _ (fun z => (qc z).trans (core z).symm)
  have ua := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨d,r,v,dx.1,gr,dv,value⟩
  have ya := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨x,p,s,xc,gp,xp,vy⟩
  have le := (rel_force_truth_l ord zf gen value vy vt).mp ⟨r,gr,rel⟩
  have uy := (random.2.1.2.2.2.1 _ ua _ ya).mp le
  exact (rep _).mpr ⟨ua,almost_trans ez nat random.2.1.1 (almost_incl ez nat P' uy) (eq ▸ yq)⟩

include ord step big reg gen va vt gb chk vp ck vl fu vu core rep varied code random nat ff map meas in
theoremₛ varying_section (ay : ent a Y h) :
    ∀ s, (Ext).mem s Y' ↔ hit Y s := by
  have hy := ff.output_mem_of_pairMember ay
  obtain ⟨ai,e⟩ := (map _ _).mp ay
  obtainₛ V₁,cut := ⟪d ∈ C | ∃ v ∈ C, entry_sat_l(a,v,G) ∧ entry_sat_l(d,v,S)⟫
  have dense : ∀ x, M.mem x Y → Dense_d M C S C (fun v => M.mem v V₁) x := by
    intro x xy y yx
    obtain_dep ⟨d,dy,wit⟩ := ((e _).mp xy).2 y yx
    exact ⟨d,dy,(cut _).mpr ⟨dy.1,wit⟩⟩
  have op := (reg.1 _).mp hy
  have op' := represents_open ez nat random meas rep
  intro s'
  constructor
  · intro hs
    obtain ⟨sa,le⟩ := (rep _).mp hs
    obtain_dep ⟨x,p,s,xc,gp,xp,vs⟩ := (two_step_fiber_l ord zf gen step gb va s').mp sa
    obtain_dep ⟨y,q,yx,yq,gq,rect⟩ := core_rect_lift Z ord step big gen vt
      (chk _ _ ck) vp vl vu xc xp gp vs ⟨X',core,le⟩
    have occ := (varied _ _).mpr ⟨ai,yx.1,q,s,u,yq,code,rect⟩
    exact ⟨y,q,s,occurrence_mem big e yx.1 occ,gq,yq,vs⟩
  rintro ⟨x,p,s,xy,gp,xp,vs⟩
  have xc := (op.1 _ xy).1
  have sa := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨x,p,s,xc,gp,xp,vs⟩
  apply op'.2.2 s' sa (proper ez sa)
  intro y ys
  obtain_dep ⟨j,q,i,jq,gq,vi,jx,_⟩ := two_step_common_l ord zf gen step big va vt
    xc xc xp xp gp gp vs vs ys.1 ys.2.2 ys.2.2
  have ty : hit Y y := ⟨j,q,i,op.2.1 _ _ xc jx xy,gq,jq,vi⟩
  obtain_dep ⟨v',bt,d,r,v,dv₁,gr,dr,readV⟩ := section_dense Z ord step big gen va vt gb ty
    (fun _ h => (op.1 _ h).1) dense
  obtain_dep ⟨dc,x,_,occ,dx⟩ := (cut _).mp dv₁
  exact ⟨v',bt,below_varying Z ord step gen va vt gb ι chk vp ck random nat vl fu vu core rep
    varied code occ ⟨dc,proper Z dc,dx⟩ dr gr readV⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
