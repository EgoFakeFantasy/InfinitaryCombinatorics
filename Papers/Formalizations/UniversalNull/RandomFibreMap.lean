import Formalizations.UniversalNull.RandomFibreGraph

/-! Evaluation is onto and reflects compatibility on the first generic fibre.
The common strengthening stays in that fibre. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

variable {Ω : M.Domain → Prop} (ord : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
variable (step : Two_step_d M B R B b A T W C S) (gb : Ω b)
    (ι : M.Domain → (Ext).Domain)
    (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    {Γ : (Ext).Domain} (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    {A' : (Ext).Domain} (va : Qval_d M B R B Ω A A')
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "mem'" => image_member_l ι inj all
include Z ord gen step gb inj all read va

theoremₛ evaluated_map_graph (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
    (big : Cond_order_d M C S C) {T' : (Ext).Domain} (vt : Qval_d M B R B Ω T T')
    (target : Cond_order_d Ext A' T' A') :
    ∃ X F : (Ext).Domain, Survives_d Ext (ι C) Γ X ∧ Cond_order_d Ext X (ι S) (ι C) ∧
      Dmap_d X (ι S) (ι C) A' T' A' F ∧
      (∀ y, (Ext).mem y A' → ∃ x, Entry_d Ext x y F) ∧
      ∀ x y, Entry_d Ext x y F ↔
        ∃ c p s, M.mem c C ∧ Ω p ∧ KPair_d M c p s ∧ ι c = x ∧ Qval_d M B R B Ω s y := by
  obtain_dep ⟨X,F,cut,law⟩ := evaluated_graph Z ord gen step gb ι inj all read va chk
  have edge := image_entry_iff_l ι inj all (KP.exists_pair kp) ez.1
  have alive c p s (hc : M.mem c C) (gp : Ω p) (key : KPair_d M c p s) : (Ext).mem (ι c) X :=
    (cut _).mpr ⟨(mem').mpr hc,ι p,(read _).mpr ⟨p,gp,rfl⟩,ι s,image_kpair_l ι all key⟩
  have onto y (hy : (Ext).mem y A') : ∃ x, Entry_d Ext x y F := by
    obtain_dep ⟨c,p,s,hc,gp,key,v⟩ := (two_step_fiber_l ord zf gen step gb va y).mp hy
    exact ⟨ι c,(law _ _).mpr ⟨c,p,s,hc,gp,key,rfl,v⟩⟩
  have ox := Insertion.restrict_order (image_cond_order_l kp ez.1 ι inj all big)
    (fun x h => ((cut x).mp h).1)
  refine ⟨X,F,cut,ox,⟨?_,?_,?_,?_,?_,?_⟩,onto,law⟩
  · intro x hx _
    obtain_dep ⟨hc,r,gr,v,key⟩ := (cut x).mp hx
    obtain_dep ⟨c,cc,rfl⟩ := (all C x).mp hc
    obtain_dep ⟨p,s,cs,rfl,rfl⟩ := image_kpair_pull_l kp ez.1 ι inj all key
    obtain_dep ⟨d,gd,dp⟩ := (read _).mp gr
    have ns : Name_d M B s := ⟨W,((two_step_mem_l step cs).mp cc).1,step.closed⟩
    obtain_dep ⟨y,sy⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
    exact ⟨y,(law _ _).mpr ⟨c,p,s,cc,inj dp ▸ gd,cs,rfl,sy⟩⟩
  · intro x y xy
    obtain_dep ⟨c,p,s,hc,gp,key,rfl,v⟩ := (law x y).mp xy
    have hy := (two_step_fiber_l ord zf gen step gb va y).mpr ⟨c,p,s,hc,gp,key,v⟩
    exact ⟨⟨alive c p s hc gp key,fun h => Insertion.proper Z hc (inj h)⟩,hy,Insertion.proper ez hy⟩
  · intro x y z xy xz
    obtain_dep ⟨c,p,s,_,_,key,rfl,v⟩ := (law x y).mp xy
    obtain_dep ⟨d,q,t,_,_,key',eq,v'⟩ := (law _ z).mp xz
    have same := inj eq
    subst d
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact qval_unique_l v v'
  · intro x y u v xu yv xy
    obtain_dep ⟨c,p,s,hc,gp,key,rfl,su⟩ := (law x u).mp xu
    obtain_dep ⟨d,q,t,hd,_,key',rfl,tv⟩ := (law y v).mp yv
    have cd := (edge c d S).mpr xy
    exact (rel_force_truth_l ord zf gen su tv vt).mp
      ⟨p,gp,((two_step_le_l step hc hd key key').mp cd).2⟩
  · rintro x y u v xu yv ⟨a,au,av⟩
    obtain_dep ⟨c,p,s,hc,gp,key,rfl,su⟩ := (law x u).mp xu
    obtain_dep ⟨d,q,t,hd,gq,key',rfl,tv⟩ := (law y v).mp yv
    obtain_dep ⟨j,r,h,jr,gr,_,jc,jd⟩ := two_step_common_l ord zf gen step big va vt
      hc hd key key' gp gq su tv au.1 au.2.2 av
    exact ⟨ι j,⟨alive j r h jc.1 gr jr,fun e => jc.2.1 (inj e),(edge j c S).mp jc.2.2⟩,
      (edge j d S).mp jd.2.2⟩
  intro y hy _
  obtain_dep ⟨x,xy⟩ := onto y hy
  exact ⟨x,y,xy,target.refl y hy⟩

theoremₛ evaluated_map (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
    (big : Cond_order_d M C S C) {T' : (Ext).Domain} (vt : Qval_d M B R B Ω T T')
    (target : Cond_order_d Ext A' T' A') :
    ∃ X F : (Ext).Domain, Survives_d Ext (ι C) Γ X ∧ Cond_order_d Ext X (ι S) (ι C) ∧
      Dmap_d X (ι S) (ι C) A' T' A' F ∧
      ∀ y, (Ext).mem y A' → ∃ x, Entry_d Ext x y F := by
  obtain_dep ⟨X,F,cut,ox,map,surj,_⟩ :=
    evaluated_map_graph Z ord gen step gb ι inj all read va chk big vt target
  exact ⟨X,F,cut,ox,map,surj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
