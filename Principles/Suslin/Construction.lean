import Rows

/-! Verify the chosen history by internal ordinal induction.
All sets, including paths through countable stages, are internal. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen


variable {M : Structure.{u}} {ω κ P E D F i B : M.Domain}

def Built (M : Structure.{u}) (ω E D F i : M.Domain) : Prop :=
  ∀ j, M.mem j i → ∃ r A, Entry_d M j r F ∧ Earlier M ω j A ∧ LevelRule M ω E D F j A r

theorem levUnique {x a b} (h : Lev M ω x a) (g : Lev M ω x b) : a = b := by
  obtain ⟨_, _, hx⟩ := h
  obtain ⟨_, _, gx⟩ := g
  exact (kpair_injective_l M hx gx).1

theorem rule_congr {r G} (h : LevelRule M ω E D F i B r)
    (iff : ∀ x, M.mem x B → ∀ y, Extends M F x y ↔ Extends M G x y) :
    LevelRule M ω E D G i B r := by
  refine ⟨fun n hn => ?_, h.2⟩
  obtain_dep ⟨a, edge, p, uniq⟩ := h.1 n hn
  refine ⟨a, edge, ⟨p.1, p.2.1, ?_, ?_, ?_⟩, uniq⟩
  · intro x hx y hy
    exact (p.2.2.1 x hx y hy).imp (iff x (p.1 x hx) y).mp (iff y (p.1 y hy) x).mp
  · exact fun x hx y hy xy => p.2.2.2.1 x hx y hy ((iff x (p.1 x hx) y).mpr xy)
  · intro req
    apply p.2.2.2.2
    intro x hx
    obtain_dep ⟨q, hq, qx, hit⟩ := req x hx
    exact ⟨q, hq, (iff q hq x).mpr qx, hit⟩

theorem restricted {f}
    (h : ∀ j r, Entry_d M j r f ↔ M.mem j i ∧ Entry_d M j r F)
    {x j} (e : Lev M ω x j) (hj : M.mem j i) (y) :
    Extends M f x y ↔ Extends M F x y := by
  obtain ⟨n, _, xn⟩ := e
  constructor
  · rintro (eq | ⟨k, m, r, a, hkm, hr, ha, hy⟩)
    · exact Or.inl eq
    · exact Or.inr ⟨k, m, r, a, hkm, ((h k r).mp hr).2, ha, hy⟩
  · rintro (eq | ⟨k, m, r, a, hkm, hr, ha, hy⟩)
    · exact Or.inl eq
    · have eq := (kpair_injective_l M hkm xn).1
      subst k
      exact Or.inr ⟨j, m, r, a, hkm, (h j r).mpr ⟨hj, hr⟩, ha, hy⟩

section
variable (N : Structure.{u})
set_predicate ValidRow[N] / validRow_m (ω E D F i) in N :=
  ⟪∃ r A, entry_sat_l(i, r, F) ∧ Earlier(ω, i, A) ∧ LevelRule(ω, E, D, F, i, A, r)⟫
end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include C

theorem rowPath (fn : M.IsSetFunction I F) (h : Built M ω E D F i) {x j} (hj : M.mem j i) (xj : Lev M ω x j) :
      ∃ A a, Earlier M ω j A ∧ Path M ω E D F j A a ∧
        ∀ y, Extends M F x y ↔ x = y ∨ M.mem y a := by
    obtain ⟨n, hn, xn⟩ := xj
    obtain_dep ⟨r, A, jr, ha, rule⟩ := h j hj
    obtain_dep ⟨a, na, pa, uniq⟩ := rule.1 n hn
    refine ⟨A, a, ha, pa, fun y => ?_⟩
    constructor
    · rintro (eq | ⟨k, m, s, b, km, ks, mb, yb⟩)
      · exact Or.inl eq
      obtain ⟨eq₁, eq₂⟩ := kpair_injective_l M km xn
      subst j n
      have := fn.2 k s r ks jr
      subst s
      exact Or.inr (uniq b mb ▸ yb)
    · exact Or.imp_right fun ya => ⟨j, n, r, a, xn, jr, na, ya⟩

theorem past_of_built (ord : M.IsOrdinal i) (hb : Earlier M ω i B)
    (fn : M.IsSetFunction I F) (h : Built M ω E D F i) :
    Past M ω F i B := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx _ _ xy yz
    obtain_dep ⟨j, hj, xj⟩ := (hb x).mp hx
    obtain_dep ⟨A, a, ha, pa, rel⟩ := rowPath C fn h hj xj
    rcases (rel y).mp xy with rfl | ya
    · exact yz
    rcases yz with rfl | ⟨k, m, s, b, km, ks, mb, zb⟩
    · exact xy
    obtain_dep ⟨l, hl, yl⟩ := (ha y).mp (pa.1 y ya)
    obtain_dep ⟨U, c, hu, pc, rel'⟩ := rowPath C fn h (ord.transitive j hj l hl) yl
    have yz : Extends M F y z := Or.inr ⟨k, m, s, b, km, ks, mb, zb⟩
    rcases (rel' z).mp yz with rfl | zc
    · exact xy
    obtain_dep ⟨v, hv, zv⟩ := (hu z).mp (pc.1 z zc)
    have za := (ha z).mpr ⟨v, (ord.mem hj).transitive l hl v hv, zv⟩
    exact (rel z).mpr (Or.inr (pa.2.2.2.1 y ya z za yz))
  · intro t x y ht _ _ tx ty
    obtain_dep ⟨j, hj, tj⟩ := (hb t).mp ht
    obtain_dep ⟨_, a, _, pa, rel⟩ := rowPath C fn h hj tj
    rcases (rel x).mp tx with rfl | xa
    · exact Or.inl ty
    rcases (rel y).mp ty with rfl | ya
    · exact Or.inr tx
    exact pa.2.2.1 x xa y ya
  · intro x hx l hl
    obtain_dep ⟨j, hj, xj⟩ := (hb x).mp hx
    rcases ord.wellOrder.linear.compare j hj l hl with eq | jl | lj
    · have := C.1.eq_of_same_members j l eq
      subst l
      exact ⟨x, hx, Or.inl rfl, x, hx, xj, Or.inl rfl⟩
    · obtain_dep ⟨s, A, ls, ha, rule⟩ := h l hl
      obtain_dep ⟨m, hm, _, _, _, a, _, ma, _, xa, _⟩ := rule.2 x ((ha x).mpr ⟨j, jl, xj⟩)
      obtain ⟨y, ym⟩ := I.total l m
      have yl : Lev M ω y l := ⟨m, hm, ym⟩
      have hy := (hb y).mpr ⟨l, hl, yl⟩
      exact ⟨y, hy, Or.inr ⟨l, m, s, a, ym, ls, ma, xa⟩, y, hy, yl, Or.inl rfl⟩
    · obtain_dep ⟨_, a, _, pa, rel⟩ := rowPath C fn h hj xj
      obtain_dep ⟨y, ya, yl⟩ := pa.2.1 l lj
      exact ⟨x, hx, Or.inl rfl, y, (hb y).mpr ⟨l, hl, yl⟩, yl, (rel y).mpr (Or.inr ya)⟩

theorem build (hw : M.IsOmega ω)
    (hk : M.IsHartogsNumber I κ ω) (hp : Earlier M ω κ P) (E D : M.Domain) :
    ∃ F, M.IsSetFunction I F ∧ Built M ω E D F κ := by
  obtain ⟨Y, pow⟩ := ZF.exists_powerSet Z P
  obtain ⟨W, prod⟩ := ZF.exists_cartesianProduct Z I ω Y
  obtain ⟨L, pool⟩ := ZF.exists_powerSet Z W
  obtain_dep ⟨F, seq, rule⟩ := history C ω E D L hk.1
  refine ⟨F, seq.2.1, ?_⟩
  intro a ha
  apply (hk.1.mem ha).inductionWithin (ValidRow M ω E D F)
  · let ρ : Env M 4 := ⟨fun j => [ω,E,D,F].get j, fun _ => ω⟩
    let φ : UnarySchema 4 := {
      code := closedₛ .neg (validRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest) }
    obtain ⟨X, mem⟩ := ZF.separation_exists_d Z φ ρ a
    refine ⟨X, fun j => ?_⟩
    rw [mem j]
    simp only [schema_read, φ, Formula.satisfies_neg_iff, validRow_sat_l M C.1]
    rfl
  · intro i _ ia ih
    have hi : M.mem i κ := ia.elim (fun eq => eq.symm ▸ ha) (hk.1.transitive a ha i)
    obtain ⟨r, hr⟩ := (seq.2.2 i).mp hi
    obtain_dep ⟨f, rest, choose⟩ := rule i hi r hr
    have edge j s : Entry_d M j s f ↔ M.mem j i ∧ Entry_d M j s F := rest.2 j s
    have dom j : M.mem j i ↔ ∃ s, Entry_d M j s f := by
      constructor
      · intro hj
        obtain ⟨s, hs⟩ := (seq.2.2 j).mp (hk.1.transitive i hi j hj)
        exact ⟨s, (edge j s).mpr ⟨hj, hs⟩⟩
      · exact fun ⟨s, hs⟩ => ((edge j s).mp hs).1
    have fn : M.IsSetFunction I f := ⟨rest.1, fun j a b ha hb =>
      seq.2.1.2 j a b ((edge j a).mp ha).2 ((edge j b).mp hb).2⟩
    have built : Built M ω E D f i := by
      intro j hj
      obtain_dep ⟨s, A, js, ha, level⟩ := ih j hj
      refine ⟨s, A, (edge j s).mpr ⟨hj, js⟩, ha, rule_congr level ?_⟩
      intro x hx y
      obtain_dep ⟨l, hl, xl⟩ := (ha x).mp hx
      exact (restricted edge xl ((hk.1.mem hi).transitive j hj l hl) y).symm
    obtain ⟨B, hb⟩ := ZF.exists_cartesianProduct Z I i ω
    have earlier : Earlier M ω i B := hb
    have sub : M.MemberSubset B P := by
      intro x hx
      obtain_dep ⟨j, hj, xj⟩ := (earlier x).mp hx
      exact (hp x).mpr ⟨j, hk.1.transitive i hi j hj, xj⟩
    have past := past_of_built C (hk.1.mem hi) earlier fn built
    obtain_dep ⟨s, hs, legal⟩ := makeRow C hw ((hk.2 i (hk.1.mem hi)).mp hi)
      earlier sub past E D pow prod pool
    obtain_dep ⟨j, _, dj, A, ha, level⟩ := choose s hs ⟨i, hi, dom, B, earlier, legal⟩
    have eq := C.1.eq_of_same_members j i (fun k => (dj k).trans (dom k).symm)
    subst j
    refine ⟨r, A, hr, ha, rule_congr level ?_⟩
    intro x hx y
    obtain_dep ⟨l, hl, xl⟩ := (ha x).mp hx
    exact restricted edge xl hl y

end InfinitaryCombinatorics.Suslin
