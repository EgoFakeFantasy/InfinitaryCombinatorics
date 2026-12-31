import Formalizations.UniversalNull.FactorBridge
import Formalizations.UniversalNull.RandomRectTruth
import Formalizations.UniversalNull.SyncFilter

/-! The point of the *full* second forcing meets every old rectangle
of the original two-step generic, including rectangles at new sections. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all

include Z Z' inj all in
theoremₛ random_tree_point (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    {Ω : M.Domain → Prop} (g : Generic_d M D V D Ω) {G' : N₁.Domain}
    (read : ∀ y, N₁.mem y G' ↔ ∃ p, Ω p ∧ ι p = y) :
    ∃ y, N₁.MemberSubset y (ι w) ∧
      ∀ s, Ω s → ∀ m, M.mem m w → ∃ x, M.mem x s ∧ Agree_d N₁ (ι m) y (ι x) := by
  have sub : N₁.MemberSubset G' (ι D) := by
    intro y hy
    obtain_dep ⟨p,gp,rfl⟩ := (read y).mp hy
    exact (mem).mpr (g.proper p gp).1
  have eq : (fun p => N₁.mem (ι p) G') = Ω := by
    funext p
    apply propext
    exact (read _).trans ⟨fun ⟨_,h,j⟩ => inj j ▸ h,fun h => ⟨p,h,rfl⟩⟩
  obtain_dep ⟨E,alpha⟩ := RandomCode.alphabet Z hw
  obtain_dep ⟨y,sy,hit,_⟩ := read_full Z hw random Z' ι inj all alpha sub (eq.symm ▸ g)
  exact ⟨y,sy,fun s gs => hit s ((read _).mpr ⟨s,gs,rfl⟩)⟩

include inj all in
theoremₛ through_tree {y : N₁.Domain}
    (read : ∀ m, M.mem m w → ∃ x, M.mem x s ∧ Agree_d N₁ (ι m) y (ι x))
    (cover : ∀ x, M.mem x s → InTree_d M w U x) : InTree_d N₁ (ι w) (ι U) y := by
  intro n hn
  obtain_dep ⟨m,hm,rfl⟩ := (all w n).mp hn
  obtain_dep ⟨x,hx,yx⟩ := read m hm
  obtain_dep ⟨v,hv,xv⟩ := cover x hx m hm
  exact ⟨ι v,(mem).mpr hv,link yx ((old_agree ι inj all).mpr xv)⟩

variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
variable {Ψ : M.Domain → Prop} (gen : Generic_d M C S C Ψ)
local_alias "first" => First_generic_d M D V Ψ
local_alias "E₁" => extension_l M zf D V D (First_generic_d M D V Ψ)
local_alias "E₂" => extension_l M zf C S C Ψ
local_alias "second" => Second_generic_d M zf D V D (First_generic_d M D V Ψ) Ψ

include Z Z' hw ord names step dst ck gen in
theoremₛ actual_point (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (iso : Miso_over_d E₂ N₁ (Gval_d M C S C Ψ) (fun x a => ι x = a)) :
    ∃ y, N₁.MemberSubset y (ι w) ∧ RectangleHits M N₁ ι w P D V d A K Ψ y := by
  obtain_dep ⟨e,chk,old,ei,Q,L,va,vj,g₂,θ,ti,ta,over,G',read⟩ :=
    factor_bridge Z ord names step dst gen ι enum onto iso
  have g := first_generic Z ord names step dst gen
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨p,gp⟩ := g.inhabited
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := first) names.2.2.1
  obtain_dep ⟨w',hw',random,_⟩ := read_random Z ord names g (g.proper p gp).1 gp va vj vp
  have nat := image_omega_kp_l e ei old zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have eq := ez.1.eq_of_same_members w' (e w) (fun x => ⟨hw'.2 _ nat.1 x,nat.2 _ hw'.1 x⟩)
  subst w'
  obtain_dep ⟨y,sy,point⟩ := random_tree_point ez Z' θ ti ta nat random g₂ read
  refine ⟨y,(over w) ▸ sy,?_⟩
  intro a q s U u ga aq _ cu rect
  obtain ⟨sw,hq,_⟩ := (two_step_mem_l step aq).mp (gen.proper a ga).1
  have gq : first q := ⟨hq.1,a,q,s,ga,aq,ord.refl q hq.1⟩
  have ns : Name_d M D s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := V) (z := D) (U := first) ns
  have good := (rect_truth Z ord g va (chk w K ck) (chk U u cu) vs).mp ⟨q,gq,rect⟩
  have gs : second Q L s' :=
    ⟨good.1,a,q,s,s',ga,aq,vs,random.2.2.1.refl s' good.1⟩
  rw [← over w,← over U]
  exact through_tree θ ti ta (point s' gs) good.2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
