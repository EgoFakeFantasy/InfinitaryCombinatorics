import LaverJoin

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

/-- Prune to nodes satisfying a local test which persists on
arbitrarily large immediate successors. The defining cut checks
all predecessors above the trunk, even at nonstandard lengths. -/
theoremₛ prune {G} (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p) (ok : M.mem t G)
    (next : ∀ x, M.mem x p → M.MemberSubset t x → M.mem x G →
      ∀ n, M.mem n ω → ∃ a, M.mem a ω ∧ M.mem n a ∧
        ∃ u, M.mem u p ∧ Fseq_end_d pairs ω u x a ∧ M.mem u G) :
    ∃ r, M.mem r A ∧ M.MemberSubset r p ∧ Trunk_d pairs ω r t ∧
      ∀ v, M.mem v r → M.MemberSubset t v → M.mem v G := by
  obtainₛ r,cut := ⟪x ∈ p | Miller.cone_sat_l(t,x) ∧
    ∀ v ∈ p, t ⊆ v → v ⊆ x → v ∈ G⟫
  have sub : M.MemberSubset r p := fun x hx => ((cut x).mp hx).1
  have tree := (trees Z pos hp).2.1
  have down : Tree_d (M := M) S r := by
    refine ⟨go sub tree.1,?_⟩
    intro x hx v vs vx
    obtain ⟨xp,comp,avoid⟩ := (cut x).mp hx
    refine (cut v).mpr ⟨tree.2 x xp v vs vx,?_,fun y hy ty yv => avoid y hy ty (go yv vx)⟩
    rcases comp with xt | tx
    · exact .inl (go vx xt)
    exact compare Z hw m vs (tree.1 t ht) (tree.1 x xp) vx tx
  have stem : Trunk_d pairs ω r t := by
    refine ⟨(cut t).mpr ⟨ht,.inl fun _ h => h,?_⟩,fun x hx => ((cut x).mp hx).2.1,?_⟩
    · intro v _ tv vt
      have eq := Z.1.eq_of_same_members v t fun y => ⟨vt y,tv y⟩
      exact eq.symm ▸ ok
    intro x hx tx n hn
    obtain ⟨xp,_,avoid⟩ := (cut x).mp hx
    obtain_dep ⟨b,hb,nb,u,up,ext,ug⟩ := next x xp tx (avoid x xp tx (fun _ h => h)) n hn
    refine ⟨b,hb,nb,u,(cut u).mpr ⟨up,.inr (go tx (Fseq_end_d.subset_l pairs ext)),?_⟩,ext⟩
    intro v vp tv vu
    by_cases vx : M.MemberSubset v x
    · exact avoid v vp tv vx
    have uv := child Z hw m (tree.1 v vp) ext vx (.inl vu)
    have eq := Z.1.eq_of_same_members v u fun y => ⟨vu y,uv y⟩
    exact eq.symm ▸ ug
  exact ⟨r,member Z pos ⟨m.1,down,t,stem⟩,sub,stem,
    fun v hv tv => ((cut v).mp hv).2.2 v (sub v hv) tv (fun _ h => h)⟩

/-- If no pure refinement meets the dense set on a barrier, prune
to paths avoiding all good nodes. Every remaining node above the
trunk still has unboundedly many immediate successors. -/
theoremₛ avoid_barrier (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p) (split : Split_d pairs ω p t) (bad : ¬ Good_d pairs ω S A D t p) :
    ∃ r, M.mem r A ∧ M.MemberSubset r p ∧ Trunk_d pairs ω r t ∧
      ∀ q, M.mem q A → M.MemberSubset q r → ¬ M.mem q D := by
  obtainₛ G,law := ⟪x ∈ p | ¬ good_sat_l(ω,S,A,D,x,p)⟫ using pairs
  obtain_dep ⟨r,hr,sub,stem,stay⟩ := prune Z hw pos m hp ht ((law t).mpr ⟨ht,bad⟩) (by
    intro x xp tx gx n hn
    apply Classical.byContradiction
    intro few
    apply ((law x).mp gx).2
    apply join Z hw pos m hp xp
    intro i hi
    obtain_dep ⟨a,ha,na,ia⟩ : ∃ a, M.mem a ω ∧ M.mem n a ∧ M.mem i a := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi n hn with eq | il | nl
      · obtain_dep ⟨a,sa,ha⟩ := hw.1.2 n hn
        exact ⟨a,ha,sa.predecessor_mem,(sa i).mpr (.inr eq)⟩
      · obtain_dep ⟨a,sa,ha⟩ := hw.1.2 n hn
        exact ⟨a,ha,sa.predecessor_mem,(sa i).mpr (.inl il)⟩
      obtain_dep ⟨a,sa,ha⟩ := hw.1.2 i hi
      exact ⟨a,ha,(sa n).mpr (.inl nl),sa.predecessor_mem⟩
    obtain_dep ⟨b,hb,ab,u,up,ext⟩ := fork Z hw pos m hp split x xp tx a ha
    have lt := ((hw.isOrdinal kp).mem hb).transitive a ab
    refine ⟨b,hb,lt i ia,u,up,ext,?_⟩
    apply Classical.byContradiction
    intro no
    exact few ⟨b,hb,lt n na,u,up,ext,(law u).mpr ⟨up,no⟩⟩)
  refine ⟨r,hr,sub,stem,?_⟩
  intro q hq inc qd
  obtain_dep ⟨_,_,v,tr⟩ := trees Z pos hq
  have tv := stem_le Z hw pos m hr stem (x := v) (by
    intro n hn
    obtain_dep ⟨a,ha,na,y,hy,e⟩ := tr.2.2 v tr.1 (fun _ h => h) n hn
    exact ⟨a,ha,na,y,inc y hy,e⟩)
  refine ((law v).mp (stay v (inc v tr.1) tv)).2 ⟨q,hq,go inc sub,tr,?_⟩
  intro Y _ tallY
  obtain_dep ⟨y,hy⟩ := tallY.1
  exact ⟨y,hy,q,hq,qd,fun _ e _ => e⟩

theoremₛ pure (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p) (split : Split_d pairs ω p t) (dense : Dense_set_d M A T A D) :
    Good_d pairs ω S A D t p := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨r,hr,_,_,miss⟩ := avoid_barrier Z hw pos m hp ht split bad
  obtain_dep ⟨q,qr,qd⟩ := dense.2 r hr (fun eq => KP.mem_irrefl_d kp A (eq ▸ hr))
  exact miss q qr.1 ((pos.2.2.2 q r).mp qr.2.2).2.2 qd

/-- Restrict a tree to a splitting node above v. The entire restriction
lies in any downward closed label covering that part of the cone. -/
theoremₛ cone_below {d} (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hr : M.mem r A) (hd : M.mem d A) (vr : M.mem v r)
    (inc : ∀ y, M.mem y r → M.MemberSubset v y → M.mem y d) :
    ∃ q, M.mem q A ∧ M.MemberSubset q r ∧ M.MemberSubset q d := by
  have tree := (m.2.1 r).mp (forget Z hw pos m hr)
  obtain_dep ⟨s,hs,vs,split⟩ := tree.2.2 v vr
  obtain_dep ⟨q,hq,_,cut⟩ := restrict Z hw pos m hr hs split
  have qr : M.MemberSubset q r := fun y hy => ((cut y).mp hy).1
  have sd := inc s hs vs
  refine ⟨q,hq,qr,?_⟩
  intro x hx
  rcases ((cut x).mp hx).2 with xs | sx
  · exact (trees Z pos hd).2.1.2 s sd x (tree.1.1 x (qr x hx)) xs
  exact inc x (qr x hx) (go vs sx)

end Laver
end InfinitaryCombinatorics.CountableSupport
