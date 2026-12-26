import InfinitaryCombinatorics.InnerModel.Lists.FirstReaching
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegular

/-! # The predecessor of the first short unbounded graph

All earlier numberings are present at this single level, even when
the first unbounded graph is partial. At a successor with no loss,
use the predecessor. At a limit with no loss, use the level itself.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "E" => p.1

set_predicate Singularizes / singularizes_m (β q) in M using E :=
  ⟪∃ i ∈ β, Fn0_d(i,β,q) ∧ Dj_unbound_d(i,β,q)⟫

set_predicate NoShortGraph / noShortGraph_m (β Y) in M using E :=
  ⟪∀ q ∈ Y, ¬ Singularizes(β,q)⟫

set_predicate PartialLoss / partialLoss_m (β q) in M using E :=
  ⟪(∀ x y z, rd_entry0_sat_l(x,y,q) → rd_entry0_sat_l(x,z,q) → y = z) ∧
    ∃ i ∈ β, ¬ ∃ a ∈ β, ∀ x ∈ i, ∀ y ∈ β, rd_entry0_sat_l(x,y,q) → y ∈ a⟫

set_predicate LosesAt / losesAt_m (F β c) in M using p,E :=
  ⟪∃ W Z, Ja_value_d(F,c,W) ∧ ja_step_sat_l(F,W,Z) ∧ ∃ q ∈ Z, PartialLoss(β,q)⟫

set_predicate ContainsRows / containsRows_m (χ μ J R β W) in M using E :=
  ⟪∀ b ∈ β, χ ∈ b → μ ∈ W ∧
    (∃ f ∈ W, rd_entry0_sat_l(b,f,J)) ∧ ∃ g ∈ W, rd_entry0_sat_l(b,g,R)⟫

set_predicate LastRegular / lastRegular_m (χ μ J R F β a Y c W) in M using p,E :=
  ⟪c ⊆ a ∧ Formula.satisfies_isOrdinal_iff(c) ∧ Ja_value_d(F,c,W) ∧
    RegularCut(W,β) ∧ ContainsRows(χ,μ,J,R,β,W) ∧
    ((c = a ∧ W = Y ∧ Formula.satisfies_isLimitOrdinal_iff(a)) ∨ (c ∈ a ∧ ∃ V, ja_step_sat_l(F,W,V) ∧
      (V = Y ∨ ∃ q ∈ V, q ∉ W ∧ PartialLoss(β,q))))⟫

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {F χ μ J R β a Y c W : M.Domain}

include Z in
theoremₛ RegularCut.no_short (cut : RegularCut (M := M) Y β) : NoShortGraph (M := M) β Y := by
  intro q qy h
  obtain_dep ⟨i,ib,fn,un⟩ := h
  obtain_dep ⟨b,bb,upper⟩ := cut.2 i ib q qy (fun x y z xy xz v => by
    rw [(fn0_function_l k fn).1.2 x y z xy xz])
  obtain_dep ⟨x,xi,y,yb,xy,by'⟩ := un b bb
  exact KP.mem_irrefl_d k b ((cut.1.1.mem bb).transitive y (upper x xi y yb xy) b by')

theoremₛ RegularCut.avoids (cut : RegularCut (M := M) Y β)
    {q : M.Domain} (qy : M.mem q Y) (bad : PartialLoss (M := M) β q) : False := by
  obtain_dep ⟨fn,i,ib,un⟩ := bad
  exact un (cut.2 i ib q qy fn)

theoremₛ regular_of_no_loss (lim : M.IsLimitOrdinal β)
    (ok : ∀ q, M.mem q Y → PartialLoss (M := M) β q → False) : RegularCut (M := M) Y β := by
  refine ⟨lim,?_⟩
  intro i ib q qy fn
  exact Classical.byContradiction fun miss => ok q qy ⟨fn,i,ib,miss⟩

include Z in
theoremₛ first_loss (lim : M.IsLimitOrdinal β) (oa : M.IsOrdinal a) (ly : Ja_value_d F a Y) (fail : ¬ RegularCut (M := M) Y β) :
    ∃ c, M.mem c a ∧ ∃ W V q, Ja_value_d F c W ∧ RegularCut (M := M) W β ∧
      Ja_step_d F W V ∧ M.mem q V ∧ ¬ M.mem q W ∧ PartialLoss (M := M) β q := by
  obtain_dep ⟨q,qy,bad⟩ : ∃ q, M.mem q Y ∧ PartialLoss (M := M) β q :=
    Classical.byContradiction fun h => fail (regular_of_no_loss lim (fun q qy bad => h ⟨q,qy,bad⟩))
  obtain_dep ⟨u,ua,L,lu,T,step,qt⟩ := (ja_value_equation_l K₀ ly q).mp qy
  obtainₛ S,read := ⟪c ∈ a | LosesAt(F,β,c)⟫
  obtain_dep ⟨c,cs,min⟩ := KP.mem_minimal_exists_d k
    ⟨u,(read u).mpr ⟨ua,L,T,lu,step,q,qt,bad⟩⟩
  obtain_dep ⟨ca,W,V,lw,hv,g,gv,hg⟩ := (read c).mp cs
  have no : RegularCut (M := M) W β := by
    apply regular_of_no_loss lim
    intro p pw hp
    obtain_dep ⟨b,bc,B,lb,D,hd,pd⟩ := (ja_value_equation_l K₀ lw p).mp pw
    exact min b ((read b).mpr ⟨oa.transitive c ca b bc,
      B,D,lb,hd,p,pd,hp⟩) bc
  exact ⟨c,ca,W,V,g,lw,no,hv,gv,fun gw => no.avoids (qy := gw) hg,hg⟩

include Z in
theoremₛ LowerRows.predecessor (lo : LowerRows (M := M) χ μ J R F β a)
    (lim : M.IsLimitOrdinal β) (cb : M.mem χ β)
    (oa : M.IsOrdinal a) (ly : Ja_value_d F a Y) :
    ∃ c W, LastRegular (M := M) χ μ J R F β a Y c W := by
  by_cases ok : RegularCut (M := M) Y β
  · have lift {c W} (lw : Ja_value_d F c W) (all : ∀ u, M.mem u a → M.MemberSubset u c) :
        ContainsRows (M := M) χ μ J R β W := by
      intro b bb hb
      obtain_dep ⟨u,ua,L,ll,ml,_,⟨f,fl,bf⟩,g,gl,bg⟩ := lo b bb hb
      have sub := ja_value_mono_l K₀ (all u ua) ll lw
      exact ⟨sub μ ml,⟨f,sub f fl,bf⟩,g,sub g gl,bg⟩
    by_cases al : M.IsLimitOrdinal a
    · exact ⟨a,Y,fun _ h => h,oa,ly,ok,lift ly oa.transitive,
        .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,al⟩⟩
    obtain_dep ⟨b,bb,hb⟩ := lim.2.2 χ cb
    obtain_dep ⟨u,ua,_⟩ := lo b bb hb
    obtain_dep ⟨c,ca,max⟩ : ∃ c, M.mem c a ∧ ∀ t, M.mem t a → ¬ M.mem c t := by
      apply Classical.byContradiction
      intro no
      refine al ⟨oa,⟨u,ua⟩,fun i ia => Classical.byContradiction fun miss => ?_⟩
      exact no ⟨i,ia,fun t ta it => miss ⟨t,ta,it⟩⟩
    have suc : M.SuccessorOf a c := by
      intro t
      constructor
      · intro ta
        rcases oa.compare_eq_l Z.1 ta ca with eq | lt | gt
        · subst t; exact .inr fun _ => Iff.rfl
        · exact .inl lt
        · exact (max t ta gt).elim
      · exact fun ht => ht.elim (oa.transitive c ca t) (fun eq => Z.1.eq_of_same_members t c eq ▸ ca)
    obtain_dep ⟨W,lw⟩ := ja_value_exists_l K₀ F c
    have sub := ja_value_mono_l K₀ (oa.transitive _ ca) lw ly
    have cw : RegularCut (M := M) W β :=
      ⟨lim,fun i ib q qw => ok.2 i ib q (sub _ qw)⟩
    refine ⟨c,W,oa.transitive _ ca,oa.mem ca,lw,cw,lift lw ?_,
      .inr ⟨ca,Y,ja_successor_l K₀ (oa.mem ca) suc lw ly,.inl (fun _ => Iff.rfl)⟩⟩
    exact fun t ta => ((suc t).mp ta).elim ((oa.mem ca).transitive t) (fun eq x hx => (eq x).mp hx)
  obtain_dep ⟨c,ca,W,V,q,lw,no,step,qv,out,bad⟩ := first_loss Z lim oa ly ok
  refine ⟨c,W,oa.transitive _ ca,oa.mem ca,lw,no,?_,.inr ⟨ca,V,step,.inr ⟨q,qv,out,bad⟩⟩⟩
  intro b bb cb
  obtain_dep ⟨u,ua,L,ll,ml,cut,⟨f,fl,bf⟩,g,gl,bg⟩ := lo b bb cb
  have uc : M.MemberSubset u c := by
    rcases oa.compare_eq_l Z.1 ua ca with eq | lt | gt
    · rw [eq]; exact fun _ h => h
    · exact (oa.mem ca).transitive u lt
    have ql := (ja_value_equation_l K₀ ll q).mpr ⟨c,gt,W,lw,V,step,qv⟩
    exact (cut.avoids ql bad).elim
  have sub := ja_value_mono_l K₀ uc ll lw
  exact ⟨sub μ ml,⟨f,sub f fl,bf⟩,g,sub g gl,bg⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
