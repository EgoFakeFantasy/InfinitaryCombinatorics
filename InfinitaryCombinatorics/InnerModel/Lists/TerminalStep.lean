import InfinitaryCombinatorics.InnerModel.Lists.NoEarlyLoss

/-! # Only the last successor step can obstruct the construction

The earlier segment contains the original charts, so reflecting
the first bad graph there forces a root reaching the cut too early.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ β r F J R H W V a Y c s d q A : M.Domain}

variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
    {ρ : M.Domain} (succ : M.SuccessorOf ρ χ) (rr : M.mem ρ r) (rm : M.mem r μ)
    (rows : RegionCharts k χ μ H J R)
    (lim : M.IsLimitOrdinal β) (cb : M.mem χ β) (bm : M.mem β μ)
    (first : FirstReaching k w μ r F β s d a Y)
include hw inf next club succ rr rm rows lim cb bm first

theoremₛ LastRegular.alternatives (last : LastRegular (M := M) χ μ J R F β a Y c W) :
    W = Y ∨ (M.SuccessorOf a c ∧ Ja_step_d F W Y) := by
  haveₛ⟨_,oc,cw,_,charts,alt⟩ := last
  rcases alt with ⟨_,eq,_⟩ | ⟨ca,P,step,bad⟩
  · exact .inl (Z.1.eq_of_same_members W Y eq)
  right
  have cmp := first.2.2.1
  have oa := (cmp.1.level_l Z).1
  haveₛ⟨t,ot,sc⟩ := KP.ordinal_successor_l k oc
  haveₛ⟨T,lt⟩ := ja_value_exists_l K₀ F t
  have same := ja_step_unique_l K₀ step (ja_successor_l K₀ oc sc cw lt)
  subst P
  rcases KP.ordinal_trichotomy_l k ot oa with eq | ta | at'
  · subst t
    exact ⟨sc,ja_successor_l K₀ oc sc cw cmp.2.1⟩
  · rcases bad with ht | ⟨x,xt,_,un⟩
    · have ty := ja_value_mem_l K₀ ta lt cmp.2.1
      obtain rfl := Z.1.eq_of_same_members T Y ht
      exact (KP.mem_irrefl_d k _ ty).elim
    have sub := ja_value_mono_l K₀ (ot.transitive _ sc.predecessor_mem) cw lt
    have lift : ContainsRows (M := M) χ μ J R β T := by
      intro b bb hb
      haveₛ⟨mw,⟨f,fw,bf⟩,g,gw,bg⟩ := charts b bb hb
      exact ⟨sub _ mw,⟨f,sub _ fw,bf⟩,g,sub _ gw,bg⟩
    have reg := first.regular_below C hw inf next club succ rr rm rows lim cb bm ta lt lift
    exact (reg.avoids xt un).elim
  · exact (KP.mem_irrefl_d k a (((sc a).mp at').elim (fun ac => oa.transitive _ ca _ ac)
      (fun eq => Z.1.eq_of_same_members _ _ eq ▸ ca))).elim

theoremₛ LastRegular.terminal (last : LastRegular (M := M) χ μ J R F β a Y c W)
    (lo : LowerRows (M := M) χ μ J R F β a)
    (lc : M.IsLimitOrdinal χ) (rb : M.mem r β) (mul : M.IsOrdinalMultiplication I β w β)
    (early : EarlySubsets I A β W) (miss : MissesCuts I χ A β) :
    M.SuccessorOf a c ∧ Ja_step_d F W Y := by
  rcases last.alternatives C hw inf next club succ rr rm rows lim cb bm first with eq | step
  · have ok := last.2.2.2.1
    subst W
    haveₛ⟨U,eu,short⟩ := first.short C hw lc cb rb mul rows lo ok early
    exact (miss U eu short).elim
  exact step

end InfinitaryCombinatorics.DoddJensen.Guessing
