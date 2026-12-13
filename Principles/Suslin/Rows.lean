import Levels
import Sequences

/-! At a countable stage meet all earlier levels by an internal ω-chain.
Duplicated paths at the new level ensure splitting even at successors. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen


structure Past (M : Structure.{u}) (ω F i B : M.Domain) : Prop where
  trans : ∀ x y z, M.mem x B → M.mem y B → M.mem z B →
    Extends M F x y → Extends M F y z → Extends M F x z
  compare : ∀ t x y, M.mem t B → M.mem x B → M.mem y B →
    Extends M F t x → Extends M F t y → Extends M F x y ∨ Extends M F y x
  reach : ∀ x, M.mem x B → ∀ j, M.mem j i →
    ∃ t, M.mem t B ∧ Extends M F t x ∧ ∃ y, M.mem y B ∧ Lev M ω y j ∧ Extends M F t y

section
variable (M : Structure.{u})

set_predicate Reach[M] / reach_m (ω i B F J n t) in M :=
  ⟪∀ j ∈ i, entry_sat_l(j, n, J) → ∃ y ∈ B, Lev(ω, y, j) ∧ Extends(F, t, y)⟫

set_predicate Under[M] / under_m (F f y) in M :=
  ⟪∃ n t, entry_sat_l(n, t, f) ∧ Extends(F, t, y)⟫

set_predicate Assigned[M] / assigned_m (ω E D F i B T n a) in M :=
  ⟪Path(ω, E, D, F, i, B, a) ∧
    ∀ x ∈ B, ∀ p, (∃ l ∈ ω, kpair_sat_l(p, x, l)) → entry_sat_l(p, n, T) → x ∈ a⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {ω κ P E D F i r B : M.Domain}
include C

theorem makePath (hw : M.IsOmega ω) (hi : M.CardinalLessOrEqual I i ω)
    (t : Past M ω F i B) {p} (hp : M.mem p B) (E D : M.Domain) :
    ∃ a, Path M ω E D F i B a ∧ M.mem p a := by
  classical
  have start : ∃ q, M.mem q B ∧ Extends M F q p ∧
      (Required M E D F i B → Hit M E D i q) := by
    by_cases h : Required M E D F i B
    · obtain_dep ⟨q, hq, qp, hit⟩ := h p hp
      exact ⟨q, hq, qp, fun _ => hit⟩
    · exact ⟨p, hp, Or.inl rfl, fun hr => False.elim (h hr)⟩
  obtain_dep ⟨q, hq, qp, hit⟩ := start
  let σ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let ψ : BinarySchema 1 := {code := closedₛ extends_m (.bound 2) (.bound 1) .newest}
  obtain_dep ⟨R, _, rel⟩ := ZF.exists_setRelationOn_of_denote Z I ψ σ B
  have edge x y : Entry_d M x y R ↔ M.mem x B ∧ M.mem y B ∧ Extends M F x y :=
    (rel x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ extends_sat_l M C.1 ..)
  have order : Cond_order_d M B R B := {
    refl := fun x hx => (edge x x).mpr ⟨hx, hx, Or.inl rfl⟩
    trans := fun x y z hx hy hz h g => (edge x z).mpr ⟨hx, hz,
      t.trans x y z hx hy hz ((edge x y).mp h).2.2 ((edge y z).mp g).2.2⟩
    zero := fun x _ h => False.elim (KP.mem_irrefl_d K B ((edge x B).mp h).2.1) }
  obtain ⟨J, inj⟩ := hi
  let ρ : Env M 5 := ⟨fun j => [ω,i,B,F,J].get j, fun _ => ω⟩
  let φ : BinarySchema 5 :=
    {code := closedₛ reach_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest}
  have sat n x : φ.denote ρ n x ↔ Reach M ω i B F J n x := readₛ reach_sat_l M C.1 ..
  have ne x (hx : M.mem x B) : x ≠ B := fun eq => KP.mem_irrefl_d K B (eq ▸ hx)
  have dense n (_ : M.mem n ω) : Dense_d M B R B (φ.denote ρ n) q := by
    intro x hx
    by_cases h : ∃ j, M.mem j i ∧ Entry_d M j n J
    · obtain ⟨j, hj, jn⟩ := h
      obtain_dep ⟨u, hu, ux, meets⟩ := t.reach x hx.1 j hj
      refine ⟨u, ⟨hu, ne u hu, (edge u x).mpr ⟨hu, hx.1, ux⟩⟩, (sat n u).mpr ?_⟩
      intro k _ kn
      exact inj.2 j k n jn kn ▸ meets
    · exact ⟨x, below_refl_l order hx.1 hx.2.1,
        (sat n x).mpr fun j hj jn => False.elim (h ⟨j, hj, jn⟩)⟩
  obtain_dep ⟨f, chain, meets⟩ := meet_family_l order Z (ZFC.dc_l I C hw) hw φ ρ dense hq (ne q hq)
  let τ : Env M 2 := ⟨fun j => [F,f].get j, fun _ => F⟩
  let χ : UnarySchema 2 := {code := closedₛ under_m (.bound 1) (.bound 2) .newest}
  obtain ⟨a, mem⟩ := ZF.separation_exists_d Z χ τ B
  have ma x : M.mem x a ↔ M.mem x B ∧ Under M F f x :=
    (mem x).trans (and_congr_right fun _ => readₛ under_sat_l M C.1 ..)
  obtain_dep ⟨e, _, he⟩ := hw.1.1
  obtain_dep ⟨u, _, eu⟩ := chain.1.2.2 e he
  have aq := (ma q).mpr ⟨hq, e, u, eu, ((edge u q).mp (meets e u eu).1.2.2).2.2⟩
  have down x (hx : M.mem x a) y (hy : M.mem y B) (xy : Extends M F x y) : M.mem y a := by
    obtain_dep ⟨xb, j, v, jv, vx⟩ := (ma x).mp hx
    exact (ma y).mpr ⟨hy, j, v, jv, t.trans v x y (meets j v jv).1.1 xb hy vx xy⟩
  refine ⟨a, ⟨fun x hx => ((ma x).mp hx).1, ?_, ?_, down, fun req _ => ⟨q, aq, hit req⟩⟩,
    down q aq p hp qp⟩
  · intro j hj
    obtain_dep ⟨n, hn, jn⟩ := inj.1.2.2 j hj
    obtain_dep ⟨v, _, nv⟩ := chain.1.2.2 n hn
    obtain_dep ⟨y, hy, lev, vy⟩ := (sat n v).mp (meets n v nv).2 j hj jn
    exact ⟨y, (ma y).mpr ⟨hy, n, v, nv, vy⟩, lev⟩
  · intro x hx y hy
    obtain_dep ⟨xb, j, v, jv, vx⟩ := (ma x).mp hx
    obtain_dep ⟨yb, k, w, kw, wy⟩ := (ma y).mp hy
    have vb := (meets j v jv).1.1
    have wb := (meets k w kw).1.1
    have wo := (hw.isOrdinal K).wellOrder.linear
    rcases wo.compare j (chain.1.input_mem_of_pairMember jv) k
        (chain.1.input_mem_of_pairMember kw) with eq | jk | kj
    · have eq := C.1.eq_of_same_members j k eq
      subst k
      exact t.compare v x y vb xb yb vx ((chain.1.1.2 j w v kw jv) ▸ wy)
    · have wv := ((edge w v).mp (chain_lower_l order Z hw chain j k v w jk jv kw)).2.2
      exact t.compare w x y wb xb yb (t.trans w v x wb vb xb wv vx) wy
    · have vw := ((edge v w).mp (chain_lower_l order Z hw chain k j w v kj kw jv)).2.2
      exact t.compare v x y vb xb yb vx (t.trans v w y vb wb yb vw wy)


/-- Inject (earlier node, copy number) into ω. For each assigned index
select a path through that node. Unassigned indices can use any path. -/
theorem makeRow (hw : M.IsOmega ω) (hi : M.CardinalLessOrEqual I i ω)
    (hb : Earlier M ω i B) (sub : M.MemberSubset B P) (t : Past M ω F i B)
    (E D : M.Domain) {Y W L} (pow : M.IsPowerSetOf Y P)
    (prod : M.IsCartesianProduct I W ω Y) (pool : M.IsPowerSetOf L W) :
    ∃ r, M.mem r L ∧ LevelRule M ω E D F i B r := by
  classical
  obtain ⟨id, idω⟩ := ZF.exists_identityBijection Z I ω
  have ww : M.CardinalLessOrEqual I ω ω := ⟨id, idω.1⟩
  have ct := ZF.countable_product_l I Z hw hi ww (show M.IsCartesianProduct I B i ω from hb)
  obtain ⟨U, hu⟩ := ZF.exists_cartesianProduct Z I B ω
  obtain ⟨T, inj⟩ := ZF.countable_product_l I Z hw ct ww hu
  let ρ : Env M 7 := ⟨fun j => [ω,E,D,F,i,B,T].get j, fun _ => ω⟩
  let φ : BinarySchema 7 := {code := closedₛ assigned_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest}
  have sat n a : φ.denote ρ n a ↔ Assigned M ω E D F i B T n a :=
    readₛ assigned_sat_l M C.1 ..
  have base : ∃ a, Path M ω E D F i B a := by
    by_cases h : ∃ p, M.mem p B
    · obtain ⟨p, hp⟩ := h
      exact (makePath C hw hi t hp E D).imp fun _ h => h.1
    · have empty x (hx : M.mem x B) := h ⟨x, hx⟩
      refine ⟨B, fun _ hx => hx, fun j hj => ?_, fun x hx => False.elim (empty x hx),
        fun x hx => False.elim (empty x hx), fun _ ex => False.elim (h ex)⟩
      obtain_dep ⟨e, _, he⟩ := hw.1.1
      obtain ⟨x, pair⟩ := I.total j e
      exact False.elim (empty x ((hb x).mpr ⟨j, hj, e, he, pair⟩))
  have total n (_ : M.mem n ω) : ∃ a, M.mem a Y ∧ φ.denote ρ n a := by
    have inY a (ha : Path M ω E D F i B a) := (pow a).mpr fun x hx => sub x (ha.1 x hx)
    by_cases h : ∃ p, Entry_d M p n T
    · obtain ⟨p, pn⟩ := h
      obtain_dep ⟨x, hx, l, _, xp⟩ := (hu p).mp (inj.1.input_mem_of_pairMember pn)
      obtain_dep ⟨a, ha, xa⟩ := makePath C hw hi t hx E D
      refine ⟨a, inY a ha, (sat n a).mpr ⟨ha, ?_⟩⟩
      rintro y _ q ⟨m, _, yq⟩ qn
      have := inj.2 p q n pn qn
      subst q
      exact (kpair_injective_l M xp yq).1 ▸ xa
    · obtain ⟨a, ha⟩ := base
      exact ⟨a, inY a ha, (sat n a).mpr ⟨ha, fun _ _ q _ qn => False.elim (h ⟨q, qn⟩)⟩⟩
  obtain_dep ⟨r, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ total
  have mem : M.mem r L := by
    apply (pool r).mpr
    intro p hp
    obtain_dep ⟨n, a, pair⟩ := fn.1.1 p hp
    have e : Entry_d M n a r := ⟨p, pair, hp⟩
    exact (prod p).mpr ⟨n, fn.input_mem_of_pairMember e, a, fn.output_mem_of_pairMember e, pair⟩
  refine ⟨r, mem, fun n hn => ?_, fun x hx => ?_⟩
  · obtain_dep ⟨a, _, na⟩ := fn.2.2 n hn
    exact ⟨a, na, ((sat n a).mp (spec n a na)).1, fun b nb => fn.1.2 n b a nb na⟩
  · obtain_dep ⟨o, ho, how⟩ := hw.1.1
    obtain_dep ⟨l, hl, hlw⟩ := hw.1.2 o how
    obtain ⟨p, xp⟩ := I.total x o
    obtain ⟨q, xq⟩ := I.total x l
    obtain_dep ⟨m, hm, pm⟩ := inj.1.2.2 p ((hu p).mpr ⟨x, hx, o, how, xp⟩)
    obtain_dep ⟨n, hn, qn⟩ := inj.1.2.2 q ((hu q).mpr ⟨x, hx, l, hlw, xq⟩)
    obtain_dep ⟨a, _, ma⟩ := fn.2.2 m hm
    obtain_dep ⟨b, _, nb⟩ := fn.2.2 n hn
    refine ⟨m, hm, n, hn, ?_, a, b, ma, nb,
      ((sat m a).mp (spec m a ma)).2 x hx p ⟨o, how, xp⟩ pm,
      ((sat n b).mp (spec n b nb)).2 x hx q ⟨l, hlw, xq⟩ qn⟩
    intro eq
    subst n
    have := inj.2 p q m pm qn
    subst q
    have eq := (kpair_injective_l M xp xq).2
    exact ho o (eq.symm ▸ hl.predecessor_mem)

end InfinitaryCombinatorics.Suslin
