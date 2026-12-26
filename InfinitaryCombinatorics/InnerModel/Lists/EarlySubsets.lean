import InfinitaryCombinatorics.InnerModel.Lists.RootTable

/-! # Bounded subsets below the first reaching height

A single root catalogue works at every diagonal point. The row is
a limit ordinal strictly between the prescribed bound and the point.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Registered / registered_m (A β v x) in M using I :=
  ⟪∃ d ∈ β, v ∈ d ∧ Formula.satisfies_isLimitOrdinal_iff(d) ∧
    ∀ B, Formula.satisfies_orderedPairMem_iff(d,B,A) → x ∈ B⟫

set_predicate EarlySubsets / earlySubsets_m (A β W) in M using I :=
  ⟪∀ v ∈ β, ∀ x ∈ W, x ⊆ v → Registered(A,β,v,x)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w χ μ r ρ F s d a Y H J R β A W c v x : M.Domain}

include C in
theoremₛ common_above (lim : M.IsLimitOrdinal β) (cb : M.mem χ β) (vb : M.mem v β) :
    ∃ b, M.mem b β ∧ M.mem χ b ∧ M.mem v b := by
  rcases lim.1.compare_eq_l Z.1 cb vb with eq | cv | vc
  · obtain_dep ⟨b,bb,h⟩ := lim.2.2 χ cb
    exact ⟨b,bb,h,eq ▸ h⟩
  · obtain_dep ⟨b,bb,h⟩ := lim.2.2 v vb
    exact ⟨b,bb,(lim.1.mem bb).transitive _ h _ cv,h⟩
  obtain_dep ⟨b,bb,h⟩ := lim.2.2 χ cb
  exact ⟨b,bb,h,(lim.1.mem bb).transitive _ h _ vc⟩

variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (club : Oc_club_filter_d μ F)
    (succ : M.SuccessorOf ρ χ) (rr : M.mem ρ r) (rm : M.mem r μ)
    (rows : RegionCharts k χ μ H J R) (tab : RootTable k w χ μ r A)
    (cb : M.mem χ β) (bm : M.mem β μ) (lim : M.IsLimitOrdinal β)
    (first : FirstReaching k w μ r F β s d a Y)
include hw inf next club succ rr rm rows tab cb bm lim first

/-- When the bounded object has already appeared, move up to a proper
segment containing it together with a sufficiently long numbering. -/
theoremₛ LowerRows.register (lo : LowerRows (M := M) χ μ J R F β a)
    (ca : M.mem c a) (cw : Ja_value_d F c W) (vb : M.mem v β) (xw : M.mem x W)
    (xv : M.MemberSubset x v) : Registered I A β v x := by
  obtain_dep ⟨b,bb,hb,vb'⟩ := common_above C lim cb vb
  obtain_dep ⟨u,ua,L,ll,ml,_,⟨f,fl,bf⟩,_⟩ := lo b bb hb
  have cmp := first.2.2.1
  have oa := (cmp.1.level_l Z).1
  have join : ∃ j T, M.mem j a ∧ Ja_value_d F j T ∧ M.mem μ T ∧ M.mem f T ∧ M.mem x T := by
    rcases oa.compare_eq_l Z.1 ca ua with eq | cu | uc
    · subst c
      exact ⟨u,L,ua,ll,ml,fl,ja_value_unique_l K₀ cw ll ▸ xw⟩
    · exact ⟨u,L,ua,ll,ml,fl,ja_value_mono_l K₀ ((oa.mem ua).transitive _ cu) cw ll _ xw⟩
    · have sub := ja_value_mono_l K₀ ((oa.mem ca).transitive _ uc) ll cw
      exact ⟨c,W,ca,cw,sub _ ml,sub _ fl,xw⟩
  obtain_dep ⟨j,T,ja,lt,mt,ft,xt⟩ := join
  obtain_dep ⟨V,cut,it⟩ := cmp.initial C hw (comparison_stage C hw inf next club)
    (oa.mem ja) lt (oa.transitive _ ja) mt
  have num : Numbers I χ b f := .inl (rows.2.2.1 b f bf)
  have xb : M.MemberSubset x b := fun y yx => (lim.1.mem bb).transitive v vb' y (xv y yx)
  obtain_dep ⟨t,e,l,Z',X,U,short,be,h,lj,tag,xx⟩ := num.bounded_mouse C hw inf next club
    succ rr rm it (oa.mem ja) lt cut hb (next.1.transitive β bm b bb) ft xt xb
  have la := KP.ordinal_mem_transitive_of_subset_l k (h.1.level_l Z).1 (oa.mem ja) lj oa.transitive ja
  have eb := first.below Z lim.1 short h la
  have oe := lim.1.mem eb
  exact ⟨e,eb,oe.transitive _ be _ vb',h.limit C,
    fun B db => tab.includes C (oe.transitive _ be _ hb) short tag xx db⟩

theoremₛ LowerRows.segment (lo : LowerRows (M := M) χ μ J R F β a)
    (ca : M.mem c a) (cw : Ja_value_d F c W) : EarlySubsets I A β W :=
  fun _ vb _ xw xv => lo.register C hw inf next club succ rr rm rows tab cb bm lim first ca cw vb xw xv

theoremₛ LowerRows.limit (lo : LowerRows (M := M) χ μ J R F β a)
    (al : M.IsLimitOrdinal a) : EarlySubsets I A β Y := by
  intro v vb x xy xv
  obtain_dep ⟨c,ca,W,cw,xw⟩ := (ja_limit_l K₀ al first.2.2.1.2.1 x).mp xy
  exact lo.register C hw inf next club succ rr rm rows tab cb bm lim first ca cw vb xw xv

end InfinitaryCombinatorics.DoddJensen.Guessing
