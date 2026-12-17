import LaverCone
import MathiasSparse

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S

variable {G : M.Domain → Prop}
theoremₛ decisions (hw : M.IsOmega ω) (pos : order) (m : aux)
    (gen : Generic_d M A T A G) {i} (hi : M.mem i ω) :
    ∃ P, G P ∧ Decides_d M ω i P := by
  let ρ := ((Definable.nilEnv ω).push ω).push i
  let φ : UnarySchema 2 := { code := closedₛ decides_m (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Decides_d M ω i p :=
    readₛ decides_sat_l M Z.1 (ρ.push p) (.bound 2) (.bound 1) .newest
  suffices ∃ p, G p ∧ φ.denote ρ p by
    obtain_dep ⟨p, hp, h⟩ := this
    exact ⟨p, hp, (read p).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s, hs, x, ix⟩ := levels Z hw m (forget Z hw pos m hp) i hi
  obtain_dep ⟨_, _, fn⟩ := (m.1 s).mp ((trees Z pos hp).2.1.1 s hs)
  obtain_dep ⟨q,hq,sub,guide⟩ := cone_at Z hw pos m hp hs
  refine ⟨q,hq,(pos.2.2.2 q p).mpr ⟨hq,hp,sub⟩,
    (read q).mpr ⟨x,fn.output_mem_of_pairMember ix,?_⟩⟩
  rintro t ht y ⟨r,pair,rt⟩
  rcases guide t ht with ts | st
  · exact fn.1.2 i y x ⟨r,pair,ts r rt⟩ ix
  obtain_dep ⟨_,_,ft⟩ := (m.1 t).mp ((trees Z pos hq).2.1.1 t ht)
  obtain_dep ⟨c,cx,cs⟩ := ix
  exact ft.1.2 i y x ⟨r,pair,rt⟩ ⟨c,cx,st c cs⟩

variable (M : Structure.{u}) in
set_predicate Fast_d / fast_m (ω f q) in M :=
  ⟪∃ n ∈ ω, ∀ t ∈ q, ∀ i ∈ ω, n ∈ i → ∀ x y,
    entry_sat_l(i,x,f) → entry_sat_l(i,y,t) → x ∈ y⟫

/-- Prune past the trunk, keeping a cofinal set of labels at every node. -/
theoremₛ fast_dense (hw : M.IsOmega ω) (pos : order) (m : aux)
    (gen : Generic_d M A T A G) {f} (fn : M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ q, G q ∧ Fast_d M ω f q := by
  let ρ := ((Definable.nilEnv ω).push ω).push f
  let φ : UnarySchema 2 := { code := closedₛ fast_m (.bound 2) (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Fast_d M ω f q :=
    readₛ fast_sat_l M Z.1 (ρ.push q) (.bound 2) (.bound 1) .newest
  suffices ∃ p, G p ∧ φ.denote ρ p by
    obtain_dep ⟨p,hp,h⟩ := this
    exact ⟨p,hp,(read p).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨_,tree,t,ht,cmp,split⟩ := trees Z pos hp
  obtain_dep ⟨n,hn,ft⟩ := (m.1 t).mp (tree.1 t ht)
  obtainₛ q,cut := ⟪u ∈ p | ∀ i ∈ ω, n ∈ i → ∀ x y,
    entry_sat_l(i,x,f) → entry_sat_l(i,y,u) → x ∈ y⟫
  have sub : M.MemberSubset q p := fun u hu => ((cut u).mp hu).1
  have stem : Trunk_d pairs ω q t := by
    refine ⟨(cut t).mpr ⟨ht,?_⟩,fun u hu => cmp u (sub u hu),?_⟩
    · intro i _ ni _ _ _ iy
      exact (KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem hn).transitive i
        (ft.input_mem_of_pairMember iy) n ni)).elim
    intro u hu tu k hk
    obtain_dep ⟨l,hl,fu⟩ := (m.1 u).mp (tree.1 u (sub u hu))
    obtain_dep ⟨x,hx,lx⟩ := fn.2.2 l hl
    obtain_dep ⟨a,ha,ka,xa⟩ : ∃ a, M.mem a ω ∧ M.mem k a ∧ M.mem x a := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare x hx k hk with eq | xk | kx
      · obtain_dep ⟨a,sa,ha⟩ := hw.1.2 k hk
        exact ⟨a,ha,sa.predecessor_mem,(sa x).mpr (.inr eq)⟩
      · obtain_dep ⟨a,sa,ha⟩ := hw.1.2 k hk
        exact ⟨a,ha,sa.predecessor_mem,(sa x).mpr (.inl xk)⟩
      obtain_dep ⟨a,sa,ha⟩ := hw.1.2 x hx
      exact ⟨a,ha,(sa k).mpr (.inl kx),sa.predecessor_mem⟩
    obtain_dep ⟨b,hb,ab,v,hv,j,r,last⟩ := split u (sub u hu) tu a ha
    have lt := ((hw.isOrdinal kp).mem hb).transitive a ab
    have len : M.IsFiniteSequenceOfLength pairs ω u l := ⟨hl,(hw.isOrdinal kp).mem hl,fu.1,fu.2.1⟩
    have eq := last.prefix_sequence.length_unique Z.1 len
    subst r
    have ext : Fseq_end_d pairs ω v u b := ⟨j,l,last⟩
    refine ⟨b,hb,lt k ka,v,(cut v).mpr ⟨hv,?_⟩,ext⟩
    intro i hi ni z y iz iy
    rcases (Fseq_end_d.entries_l pairs Z.1 ext last.prefix_sequence.2.2.2 i y).mp iy with old | ⟨rfl,rfl⟩
    · exact ((cut u).mp hu).2 i hi ni z y iz old
    exact (fn.1.2 _ _ _ lx iz) ▸ lt x xa
  have hq : M.mem q A := by
    refine member Z pos ⟨m.1,⟨go sub tree.1,?_⟩,t,stem⟩
    intro u hu v vs vu
    refine (cut v).mpr ⟨tree.2 u (sub u hu) v vs vu,?_⟩
    rintro i hi ni x y ix ⟨c,cy,cv⟩
    exact ((cut u).mp hu).2 i hi ni x y ix ⟨c,cy,vu c cv⟩
  exact ⟨q,hq,(pos.2.2.2 q p).mpr ⟨hq,hp,sub⟩,
    (read q).mpr ⟨n,hn,fun u hu => ((cut u).mp hu).2⟩⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
