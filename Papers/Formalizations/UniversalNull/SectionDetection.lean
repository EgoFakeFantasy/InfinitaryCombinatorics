import Formalizations.UniversalNull.SectionBoolean

/-! Section membership detects the order. For each initial condition it suffices to compare on one generic through that condition, which will allow the generic to come from a larger model. -/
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

include ord step big reg hw py names in
theoremₛ order_by_sections (hx : M.mem X D) (hy : M.mem Y D)
    (test : ∀ p, M.mem p B → ent p b R → ∃ Ω, Generic_d M B R B Ω ∧ Ω p ∧
      ∀ s, inB Ω X s → inB Ω Y s) : ent X Y V := by
  refine (reg.2.2 _ _).mpr ⟨hx,hy,?_⟩
  intro x xx
  have op := (reg.1 _).mp hx
  have xc := (op.1 x xx).1
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨d,dx,avoid⟩ := Prefix.gap_below Z reg hy xc no
  obtain_dep ⟨p,s,dp,sw,hp,_⟩ := (step.conditions d).mp dx.1
  obtain_dep ⟨Ω,gs,gp,le⟩ := test p hp.1 hp.2.2
  have gb := gs.upward _ _ gp step.base hp.2.2
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
    (show Name_d M B s from ⟨W,sw,step.closed⟩)
  have hs := (two_step_fiber_l ord zf gs step gb va s').mpr ⟨d,p,s,dx.1,gp,dp,vs⟩
  have oa := (Prefix.read_full_random Z ord gs e hw py names inj full step.base gb va vt vp).2.2.1
  have ys := le s' ⟨d,p,s,op.2.1 _ _ xc dx xx,gp,dp,vs⟩
  exact Prefix.no_fiber_overlap Z ord step big reg gs va vt hy dx.1 dp gp vs avoid ys
    ⟨s',below_refl_l oa hs (proper (preserves_zfc_l ord Z gs) hs),oa.refl _ hs⟩

include ord step big reg alg hw py names onto in
theoremₛ equal_by_sections (hx : M.mem X D) (hy : M.mem Y D)
    (test : ∀ Ω, Generic_d M B R B Ω → ∀ s, inB Ω X s ↔ inB Ω Y s) : X = Y := by
  refine alg.order.antisymm _ _ hx hy
    (order_by_sections Z ord step big reg hw py names hx hy ?_)
    (order_by_sections Z ord step big reg hw py names hy hx ?_)
  · intro p hp _
    obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
    exact ⟨Ω,gs,gp,fun s => (test Ω gs s).mp⟩
  intro p hp _
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  exact ⟨Ω,gs,gp,fun s => (test Ω gs s).mpr⟩

def MatchesSections (B R D V z I J o h : M.Domain) : Prop :=
  ∀ Ω, Generic_d M B R B Ω →
    let N := extension_l M zf B R B Ω
    ∃ (nz : N.Models ZFC) (e : M.Domain → N.Domain) (K H a F G : N.Domain),
      Function.Injective e ∧ (∀ x y, N.mem y (e x) ↔ ∃ u, M.mem u x ∧ e u = y) ∧
      BooleanZF.Cba_d (kpB nz) K H a ∧ BooleanZF.Bh_d (kpB nz) (e D) (e V) (e z) K H a F ∧
      BooleanZF.Bh_d (kpB nz) (e I) (e J) (e o) K H a G ∧
      (∀ Y, M.mem Y D → ∀ y, Entry_d N (e Y) y F ↔ ∀ s, N.mem s y ↔
        Prefix.InFiber M Z B R Ω Y s) ∧
      ∀ X Y, ent X Y h → ∀ y, Entry_d N (e X) y G → Entry_d N (e Y) y F

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
