import Formalizations.UniversalNull.CoreDecision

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

include ord step big reg hw py names book rand old ck cl tab ff map onto in
theoremₛ core_mono (ax : ent a x h) (cy : ent c y h) (ac : ent a c J) : ent x y V := by
  have hx := ff.output_mem_of_pairMember ax
  have hy := ff.output_mem_of_pairMember cy
  obtain ⟨X,mx,xa⟩ := open_represents Z hw rand ((old.1 _).mp (ff.input_mem_of_pairMember ax))
  obtain ⟨Y,my,yc⟩ := open_represents Z hw rand ((old.1 _).mp (ff.input_mem_of_pairMember cy))
  have le := (represents_order Z hw rand mx.1 xa yc).mp (((old.2.2 _ _).mp ac).2.2)
  refine (reg.2.2 _ _).mpr ⟨hx,hy,?_⟩
  intro q qx
  by_contra qy
  have op := (reg.1 _).mp hx
  have qc := (op.1 _ qx).1
  obtain_dep ⟨d,dq,no⟩ := Prefix.gap_below Z reg hy qc qy
  obtain_dep ⟨N₁,nz,e,P',A',T',s',inj,all,nat,random,_,view⟩ :=
    view_at Z ord step big reg hw py names book rand ck cl tab ff map enum onto dq.1
  obtain_dep ⟨X',cx⟩ := cores nz (e w) P' (e L) (e X)
  obtain_dep ⟨Y',cy'⟩ := cores nz (e w) P' (e L) (e Y)
  have sx := (view _ _ _ _ ax mx.1 xa cx).1 (op.2.1 _ _ qc dq qx)
  have sub := core_almost Z nz e inj all hw py nat random.2.1.1 book cx cy' my.1 le
  exact (view _ _ _ _ cy my.1 yc cy').2 no (almost_trans nz nat random.2.1.1 sx sub)

include ord step big reg alg hw py names book rand old ck cl tab ff map ground onto in
theoremₛ core_disjoint (ax : ent a x h) (cy : ent c y h)
    (dis : BooleanZF.Meet_d pairs I J a c z) : BooleanZF.Meet_d pairs D V x y z := by
  have hx := ff.output_mem_of_pairMember ax
  have hy := ff.output_mem_of_pairMember cy
  obtain ⟨X,Y,mx,my,xa,yc,raw⟩ := raw_disjoint Z hw rand old ground
    (ff.input_mem_of_pairMember ax) (ff.input_mem_of_pairMember cy) dis
  obtain ⟨u,m⟩ := alg.meet _ _ hx hy
  suffices u = z from this ▸ m
  by_contra nz
  obtain ⟨d,du⟩ := nonempty_open Z reg nz
  obtain ⟨dx,dy⟩ := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d hx hy m _).mp du
  obtain_dep ⟨N₁,z',e,P',A',T',s',inj,all,nat,random,sa,view⟩ :=
    view_at Z ord step big reg hw py names book rand ck cl tab ff map enum onto
      ((((reg.1 _).mp hx).1 d dx).1)
  obtain_dep ⟨X',cx⟩ := cores z' (e w) P' (e L) (e X)
  obtain_dep ⟨Y',cy'⟩ := cores z' (e w) P' (e L) (e Y)
  obtain_dep ⟨v,vx,vy⟩ := common_point z' nat random sa
    ((view _ _ _ _ ax mx xa cx).1 dx) ((view _ _ _ _ cy my yc cy').1 dy)
  exact cores_disjoint Z e inj all hw py book cx cy' raw v vx vy

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
