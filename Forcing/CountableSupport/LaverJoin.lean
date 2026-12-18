import LaverStem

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

/-! A barrier of cones below members of D. We test even on sets
which need not be closed under initial segments. This makes the
barrier hereditary when passing to descendants of a chosen node. -/
section
variable (M : Structure.{u})

set_predicate TallTree_d / tallTree_m (S r) in M :=
  ⟪(∃ x, x ∈ r) ∧ ∀ x ∈ r, ∀ t ∈ S, ∃ y ∈ r, x ⊆ y ∧ ¬ y ⊆ t⟫

set_predicate Covers_d / covers_m (A v q D d) in M :=
  ⟪d ∈ A ∧ d ∈ D ∧ ∀ x ∈ q, v ⊆ x → x ∈ d⟫

set_predicate Barrier_d / barrier_m (S A D q) in M :=
  ⟪∀ r, r ⊆ q → tallTree_sat_l(S,r) → ∃ v ∈ r, ∃ d, covers_sat_l(A,v,q,D,d)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Pure_d / pure_m (ω S A D t p q) in M using I :=
  ⟪q ∈ A ∧ q ⊆ p ∧ trunk_sat_l(ω,q,t) ∧ barrier_sat_l(S,A,D,q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Good_d / good_m (ω S A D t p) in M using I :=
  ⟪∃ q, pure_sat_l(ω,S,A,D,t,p,q)⟫

theoremₛ tall (hw : M.IsOmega ω) (m : aux) (hr : M.mem r B) : TallTree_d M S r := by
  have tree := (m.2.1 r).mp hr
  obtain_dep ⟨e,he,_⟩ := tree.2.1
  refine ⟨⟨e,he⟩,?_⟩
  intro x hx t ht
  obtain_dep ⟨s,hs,xs,split⟩ := tree.2.2 x hx
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨a,ha,_,u,hu,su⟩ := split o ho
  obtain_dep ⟨b,_,ab,v,hv,sv⟩ := split a ha
  by_cases ut : M.MemberSubset u t
  · refine ⟨v,hv,go xs (Fseq_end_d.subset_l pairs sv),fun vt => ?_⟩
    have eq := siblings Z m ht su sv ut vt
    exact KP.mem_irrefl_d kp b (eq ▸ ab)
  exact ⟨u,hu,go xs (Fseq_end_d.subset_l pairs su),ut⟩

include Z in
theoremₛ descendants (hr : TallTree_d M S r) (vz : M.mem v r) :
    ∃ Y, TallTree_d M S Y ∧ ∀ y, M.mem y Y ↔ M.mem y r ∧ M.MemberSubset v y := by
  obtainₛ Y,law := ⟪y ∈ r | v ⊆ y⟫
  refine ⟨Y,⟨⟨v,(law v).mpr ⟨vz,fun _ h => h⟩⟩,?_⟩,law⟩
  intro y hy t ht
  obtain ⟨yr,vy⟩ := (law y).mp hy
  obtain_dep ⟨z,hz,yz,zt⟩ := hr.2 y yr t ht
  exact ⟨z,(law z).mpr ⟨hz,go vy yz⟩,yz,zt⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Piece_d / piece_m (ω A D p u q) in M using I :=
  ⟪q ∈ A ∧ q ⊆ p ∧ trunk_sat_l(ω,q,u) ∧ q ∈ D⟫

/-- Keep one label per surviving immediate child. Above a suitable
node of any tall test the new tree and its label agree exactly.
The label is also a subtree, which matters for iterated refinements. -/
theoremₛ weave (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p)
    (many : ∀ n, M.mem n ω → ∃ a, M.mem a ω ∧ M.mem n a ∧
      ∃ u, M.mem u p ∧ Fseq_end_d pairs ω u t a ∧ ∃ q, Piece_d pairs ω A D p u q) :
    ∃ Q, M.mem Q A ∧ M.MemberSubset Q p ∧ Trunk_d pairs ω Q t ∧
      ∀ r, M.MemberSubset r Q → TallTree_d M S r →
        ∃ z, M.mem z r ∧ ∃ q, M.mem q D ∧ M.MemberSubset q Q ∧
          ∀ y, M.mem y Q → M.MemberSubset z y → M.mem y q := by
  obtainₛ C,cut := ⟪u ∈ p | (∃ a, fseq_end_sat_l(ω,u,t,a)) ∧
    ∃ q, piece_sat_l(ω,A,D,p,u,q)⟫ using pairs
  let ρ := ((((Definable.nilEnv p).push ω).push A).push D).push p
  let φ : BinarySchema 4 := {
    code := closedₛ piece_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read u q : φ.denote ρ u q ↔ Piece_d pairs ω A D p u q :=
    readₛ piece_sat_l pairs Z.1 ((ρ.push u).push q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := C) (Y := A) (by
    intro u hu
    obtain_dep ⟨q,hq⟩ := ((cut u).mp hu).2.2
    exact ⟨q,hq.1,(read u q).mpr hq⟩)
  obtain_dep ⟨Y,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨Q,un⟩ := KP.exists_union kp Y
  have info u q (e : Entry_d M u q F) :
      (∃ a, Fseq_end_d pairs ω u t a) ∧ Piece_d pairs ω A D p u q :=
    ⟨((cut u).mp (fn.input_mem_of_pairMember e)).2.1,(read u q).mp (choose u q e)⟩
  have put {u q x} (e : Entry_d M u q F) (hx : M.mem x q) : M.mem x Q :=
    (un x).mpr ⟨q,(ran q).mpr ⟨u,e⟩,hx⟩
  have find x (hx : M.mem x Q) : ∃ u q, Entry_d M u q F ∧ M.mem x q := by
    obtain_dep ⟨q,hq,xq⟩ := (un x).mp hx
    obtain_dep ⟨u,e⟩ := (ran q).mp hq
    exact ⟨u,q,e,xq⟩
  have sub : M.MemberSubset Q p := by
    intro x hx
    obtain_dep ⟨u,q,e,xq⟩ := find x hx
    exact (info u q e).2.2.1 x xq
  have tree := (trees Z pos hp).2.1
  have down : Tree_d (M := M) S Q := by
    refine ⟨go sub tree.1,?_⟩
    intro x hx y hy yx
    obtain_dep ⟨u,q,e,xq⟩ := find x hx
    exact put e ((trees Z pos (info u q e).2.1).2.1.2 x xq y hy yx)
  have root : Split_d pairs ω Q t := by
    intro n hn
    obtain_dep ⟨a,ha,na,u,hu,ext,good⟩ := many n hn
    obtain_dep ⟨q,_,e⟩ := fn.2.2 u ((cut u).mpr ⟨hu,⟨a,ext⟩,good⟩)
    exact ⟨a,ha,na,u,put e (info u q e).2.2.2.1.1,ext⟩
  have comp x (hx : M.mem x Q) : Cone_d M t x := by
    obtain_dep ⟨u,q,e,xq⟩ := find x hx
    obtain_dep ⟨⟨a,ext⟩,_,_,stem,_⟩ := info u q e
    have tu := Fseq_end_d.subset_l pairs ext
    rcases stem.2.1 x xq with xu | ux
    · exact compare Z hw m (down.1 x hx) (tree.1 t ht) (down.1 u (put e stem.1)) xu tu
    exact .inr (go tu ux)
  have trunk : Trunk_d pairs ω Q t := by
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨_,_,_,u,hu,ext⟩ := root o ho
    refine ⟨down.2 _ hu t (tree.1 t ht) (Fseq_end_d.subset_l pairs ext),comp,?_⟩
    intro x hx tx
    by_cases xt : M.MemberSubset x t
    · have eq := Z.1.eq_of_same_members x t fun y => ⟨xt y,tx y⟩
      exact eq.symm ▸ root
    obtain_dep ⟨v,q,e,xq⟩ := find x hx
    obtain_dep ⟨⟨_,ev⟩,_,_,stem,_⟩ := info v q e
    intro n hn
    obtain_dep ⟨a,ha,na,y,hy,ey⟩ := stem.2.2 x xq
      (child Z hw m (down.1 x hx) ev xt (stem.2.1 x xq)) n hn
    exact ⟨a,ha,na,y,put e hy,ey⟩
  refine ⟨Q,member Z pos ⟨m.1,down,t,trunk⟩,sub,trunk,?_⟩
  intro r rq grow
  obtain_dep ⟨x,hx⟩ := grow.1
  obtain_dep ⟨z,hz,_,zt⟩ := grow.2 x hx t (tree.1 t ht)
  obtain_dep ⟨u,q,e,zq⟩ := find z (rq z hz)
  obtain_dep ⟨⟨a,ext⟩,_,_,stem,qd⟩ := info u q e
  have uz := child Z hw m (down.1 z (rq z hz)) ext zt (stem.2.1 z zq)
  have inside y (hy : M.mem y Q) (zy : M.MemberSubset z y) : M.mem y q := by
    obtain_dep ⟨v,l,g,yl⟩ := find y hy
    obtain_dep ⟨⟨b,ev⟩,_,_,tr,_⟩ := info v l g
    have vy := child Z hw m (down.1 y hy) ev (fun yt => zt (go zy yt)) (tr.2.1 y yl)
    have ab := siblings Z m (down.1 y hy) ext ev (go uz zy) vy
    subst b
    have uv := fseq_end_rebuild_l pairs Z.1 ext ev
    subst v
    exact (fn.1.2 u l q g e) ▸ yl
  exact ⟨z,hz,q,qd,fun x hx => put e hx,inside⟩

/-- Join pure barriers over arbitrarily large immediate successors. -/
theoremₛ join (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A)
    (ht : M.mem t p)
    (many : ∀ n, M.mem n ω → ∃ a, M.mem a ω ∧ M.mem n a ∧
      ∃ u, M.mem u p ∧ Fseq_end_d pairs ω u t a ∧ Good_d pairs ω S A D u p) :
    Good_d pairs ω S A D t p := by
  obtainₛ H,lawH := ⟪q ∈ A | barrier_sat_l(S,A,D,q)⟫
  obtain_dep ⟨Q,hQ,sub,trunk,hit⟩ := weave Z hw pos m hp ht (D := H) (by
    intro n hn
    obtain_dep ⟨a,ha,na,u,hu,ext,q,hq,qp,stem,bar⟩ := many n hn
    exact ⟨a,ha,na,u,hu,ext,q,hq,qp,stem,(lawH q).mpr ⟨hq,bar⟩⟩)
  refine ⟨Q,hQ,sub,trunk,?_⟩
  intro r rq grow
  obtain_dep ⟨z,hz,q,qd,_,inside⟩ := hit r rq grow
  have bar := ((lawH q).mp qd).2
  obtain_dep ⟨L,tl,law⟩ := descendants Z grow hz
  obtain_dep ⟨v,hv,d,hd,dd,hit⟩ := bar L (fun y hy =>
    inside y (rq y ((law y).mp hy).1) ((law y).mp hy).2) tl
  obtain ⟨vr,zv⟩ := (law v).mp hv
  exact ⟨v,vr,d,hd,dd,fun y hy vy => hit y (inside y hy (go zv vy)) vy⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
