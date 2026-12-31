import SlalomEnvelope
import HullDecode

/-! The two checked sets used for tracing belong to the ground. Only the first selector ranges over the larger space. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

/-- A master condition puts the chosen envelope and then the chosen
continuation back in the original hull. Both choices use ground traces
of *checked* sets. No closure of N under new reals is assumed. -/
theoremₛ hull_envelope (hull : Hsub_d pairs ω χ I N)
    (pairClosed : PairClosed M P) (trans : M.TransitiveSet P)
    {d c} (pick : Chooser Z envSchema P b d) (nd : M.mem d N)
    (sel : Chooser Z pairSchema P b c) (nc : M.mem c N)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (master : Mstr_d M B R B N m) (gm : U m)
    (bn : Inside M P N B) (rn : Inside M P N R) (wn : Inside M P N ω)
    (cn : Inside M P N C) (dn : Inside M P N D) (vn : Inside M P N V)
    (hn : Inside M P N H) (fam : Inside M P N W)
    (qn : Inside M P N q) (gn : Inside M P N g)
    (outer : Inside M P N W₀) (trace : Traced M N b W₀) (prod : M.IsCartesianProduct pairs X D W)
    (trace' : Traced M N b X) (kept : atRow B R U)
    (pred : Predictors pairs ω A₀ u₀ W Y₀ H) (inner : Room pairs u₀ v₀)
    (mid : Budget_d pairs ω v₀) (bigger : Room pairs v₀ h₀) (sp : Space_d pairs ω A₀ h₀ W₀)
    (choices : ∀ l, M.mem l ω →
      ∃ r f, Active M B D V U r ∧ Option_d M ω C D V H W q g l r f) :
    ∃ h, M.mem h W₀ ∧ M.mem h N ∧ ∀ k, M.mem k ω →
      ∃ l, M.mem l ω ∧ M.mem k l ∧ ∃ r f, M.mem r N ∧ M.mem f N ∧
      Active M B D V U r ∧ Option_d M ω C D V H W q g l r f ∧ Tail_d M ω l f h := by
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hull.1
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G,gv⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name gv e chk
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  obtain_dep ⟨a,an,key⟩ := inside_context Z hull pairClosed wn bn cn dn vn hn fam qn gn
  have key' := image_context e all key
  have cof := (checked_iff Z row.base ez e chk).mp kept
  obtain_dep ⟨a',pair₀⟩ := pairs.total a W₀
  have inside := Inside.pair Z hull pairClosed an outer pair₀
  -- First select an envelope in the larger checked space.
  obtain_dep ⟨v,lift,hv,cover⟩ :=
    hull_witness Z hull pairClosed pick nd row gen bn rn inside e chk filter _
      (env_law ez.1 key' (image_kpair_l e all pair₀) G)
      (envelope ez nat (image_positive Z ez e inj all pred.pos)
        (image_budget Z ez e inj all pred.width) (image_room Z ez e inj all inner) (by
          intro f hf
          obtain ⟨t,ht,rfl⟩ := (all W f).mp hf
          exact image_fits Z ez e inj all ((pred.space t).mp ht)) (by
          intro z fit
          obtain_dep ⟨h,hh,sub⟩ := absorb Z ez e inj all hull.1 nat pred.family cof pred.pos mid bigger fit
          exact ⟨e h,mem.mpr ((sp h).mpr hh),sub⟩) (by
          intro u hu
          obtain ⟨l,hl,rfl⟩ := (all ω u).mp hu
          obtain_dep ⟨r,f,active,opt⟩ := choices l hl
          exact ⟨e f,e r,(option_iff Z ez e inj all).mpr opt,
            ((RowQuotient.accepted_iff Z ez.1 e all inj filter D V r).mpr active).2⟩))
  obtain ⟨h,hh,rfl⟩ := (all W₀ v).mp hv
  have hN := traced_mem Z hull row bn.2 rn.2 trace gen master gm e chk all inj hh lift
  refine ⟨h,hh,hN,?_⟩
  intro k hk
  -- Only the requested lower bound k is fixed at this point.
  obtain_dep ⟨t,tn,code⟩ := inside_triple Z hull pairClosed an
    (show Inside M P N h from ⟨trans W₀ outer.1 h hh,hN⟩)
    (show Inside M P N k from ⟨trans ω wn.1 k hk,hull_nat Z hull wn.2 k hk⟩)
  obtain_dep ⟨z,nz,L,hL,kL,u,y,pair,op,acc,tail⟩ :=
    hull_witness Z hull pairClosed sel nc row gen bn rn tn e chk filter _
      (pair_law ez.1 key' (image_triple e all code) G) (by
        obtain_dep ⟨l,hl,kl,f,⟨r,op,acc⟩,tail⟩ := cover _ (mem.mpr hk)
        obtain_dep ⟨w,pair⟩ := (pairing ez).total r f
        exact ⟨w,l,hl,kl,r,f,pair,op,acc,tail⟩)
  obtain ⟨l,hl,rfl⟩ := (all ω L).mp hL
  obtain ⟨r,hr,rfl⟩ := (all D u).mp op.1
  obtain ⟨f,hf,rfl⟩ := (all W y).mp op.2.1
  obtain_dep ⟨x,rf⟩ := (pairs).total r f
  have eq := kpair_unique_l (later) ez.1 pair (image_kpair_l e all rf)
  have xn := traced_mem Z hull row bn.2 rn.2 trace' gen master gm e chk all inj
    ((prod x).mpr ⟨r,hr,f,hf,rf⟩) (eq ▸ nz)
  obtain ⟨nr,nf⟩ := hull_coords Z hull xn rf
  refine ⟨l,hl,mem.mp kL,r,f,nr,nf,(RowQuotient.accepted_iff Z ez.1 e all inj filter D V r).mp ⟨op.1,acc⟩,
    (option_iff Z ez e inj all).mp op,?_⟩
  intro i hi il x ix
  exact (edge i x h).mpr (tail _ (mem.mpr hi) (fun a => il (mem.mp a)) _ ((edge i x f).mp ix))

end Narrow

end InfinitaryCombinatorics.CountableSupport
