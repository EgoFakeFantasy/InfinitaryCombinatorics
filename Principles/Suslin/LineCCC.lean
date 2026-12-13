import ChainLine

/-! A condition in the upper endpoint avoiding the lower endpoint
represents an interval. Compatible representatives force overlap. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})
set_predicate Represents[M] / represents_m (Q S X L G a p) in M :=
  ⟪∃ l ∈ X, ∃ r ∈ X, p ∈ r ∧ Avoid(Q, S, l, p) ∧
    ∀ z ∈ X, entry_sat_l(l, z, L) → entry_sat_l(z, r, L) → entry_sat_l(a, z, G)⟫
end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H Q S X L A B D U V x y z : M.Domain}


variable (O : Cond_order_d M Q S Q) (atom : Atomless M Q S)
variable (c : CutLine M Q S D X L)

include c in
theorem CutLine.cross (hx : M.mem x X) (hy : M.mem y X)
    (zx : ¬ M.mem z x) (zy : M.mem z y) : Entry_d M x y L := by
  have n : ¬ Inc M y x := fun h => zx (h z zy)
  exact (c.edge x y).mpr ⟨hx, hy, (c.comp x (c.chain hx) y (c.chain hy)).resolve_right n, n⟩

include c in
theorem CutLine.overlap (o : DenseOrder M X L) (ha : M.mem A X) (hb : M.mem B X)
    (hu : M.mem U X) (hv : M.mem V X) (za : ¬ M.mem z A) (zb : M.mem z B)
    (zu : ¬ M.mem z U) (zv : M.mem z V) :
    ∃ t, M.mem t X ∧ Entry_d M A t L ∧ Entry_d M t B L ∧
      Entry_d M U t L ∧ Entry_d M t V L := by
  have middle l (hl : M.mem l X) (zl : ¬ M.mem z l) :
      ∃ t, M.mem t X ∧ Entry_d M l t L ∧ Entry_d M t B L ∧ Entry_d M t V L := by
    rcases c.comp B (c.chain hb) V (c.chain hv) with bv | vb
    · obtain_dep ⟨t, ht, lt, tb⟩ := o.2.2.2 l hl B hb (c.cross hl hb zl zb)
      exact ⟨t, ht, lt, tb, (c.edge t V).mpr ⟨ht, hv, (c.lt tb).1.trans bv,
        fun vt => (c.lt tb).2 (bv.trans vt)⟩⟩
    obtain_dep ⟨t, ht, lt, tv⟩ := o.2.2.2 l hl V hv (c.cross hl hv zl zv)
    exact ⟨t, ht, lt, (c.edge t B).mpr ⟨ht, hb, (c.lt tv).1.trans vb,
      fun bt => (c.lt tv).2 (vb.trans bt)⟩, tv⟩
  rcases c.comp A (c.chain ha) U (c.chain hu) with au | ua
  · obtain_dep ⟨t, ht, ut, tb, tv⟩ := middle U hu zu
    exact ⟨t, ht, (c.edge A t).mpr ⟨ha, ht, au.trans (c.lt ut).1,
      fun ta => (c.lt ut).2 (ta.trans au)⟩, tb, ut, tv⟩
  obtain_dep ⟨t, ht, e, tb, tv⟩ := middle A ha za
  exact ⟨t, ht, e, tb, (c.edge U t).mpr ⟨hu, ht, ua.trans (c.lt e).1,
    fun tu => (c.lt e).2 (tu.trans ua)⟩, tv⟩

include C O c in
theorem CutLine.ccc (o : DenseOrder M X L) (cc : Ccc_d M I ω Q S Q) : LineCCC I ω X L := by
  intro A G rows disjoint
  let ρ : Env M 5 := ⟨fun i => [Q,S,X,L,G].get i, fun _ => Q⟩
  let φ : BinarySchema 5 := {
    code := closedₛ represents_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  have sat a p : φ.denote ρ a p ↔ Represents M Q S X L G a p := readₛ represents_sat_l M C.1 ..
  have total a (ha : M.mem a A) : ∃ p, M.mem p Q ∧ φ.denote ρ a p := by
    obtain_dep ⟨l, hl, r, hr, lr, row⟩ := rows a ha
    obtain_dep ⟨x, xr, xl⟩ := (c.lt lr).witness
    obtain_dep ⟨p, hp, px, av⟩ := (c.regular hl).2.2 x ((c.regular hr).1 x xr) xl
    exact ⟨p, hp, (sat a p).mpr ⟨l, hl, r, hr, (c.regular hr).2.1 x xr p hp px, av, row⟩⟩
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ total
  have eq a b p q (ap : Entry_d M a p f) (bq : Entry_d M b q f)
      (pq : Cmp_d M Q S Q p q) : a = b := by
    obtain_dep ⟨l, hl, r, hr, pr, av, row⟩ := (sat a p).mp (spec a p ap)
    obtain_dep ⟨u, hu, v, hv, qv, av', row'⟩ := (sat b q).mp (spec b q bq)
    obtain_dep ⟨z, ⟨hz, _, zp⟩, zq⟩ := pq
    obtain_dep ⟨t, ht, lt, tr, ut, tv⟩ := c.overlap o hl hr hu hv (av z hz zp)
      ((c.regular hr).2.1 p pr z hz zp) (av' z hz zq) ((c.regular hv).2.1 q qv z hz zq)
    exact disjoint a (fn.input_mem_of_pairMember ap) b (fn.input_mem_of_pairMember bq)
      t ht (row t ht lt tr) (row' t ht ut tv)
  obtain ⟨W, hw⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have sub p (hp : M.mem p W) : M.mem p Q := by
    obtain ⟨a, ap⟩ := (hw p).mp hp
    exact fn.output_mem_of_pairMember ap
  have anti : Antichain_d M Q S Q W := by
    refine ⟨fun p hp => ⟨sub p hp, ne_of_mem C (sub p hp)⟩, fun p q hp hq pq => ?_⟩
    obtain ⟨a, ap⟩ := (hw p).mp hp
    obtain ⟨b, bq⟩ := (hw q).mp hq
    have := eq a b p q ap bq pq
    subst b
    exact fn.1.2 a p q ap bq
  have inj : M.IsSetInjectionFromTo I f A W := by
    refine ⟨⟨fn.1, fn.2.1, ?_⟩, fun a b p ap bp => ?_⟩
    · exact fun a ha => (fn.2.2 a ha).imp fun p h => ⟨(hw p).mpr ⟨a, h.2⟩, h.2⟩
    have hp := fn.output_mem_of_pairMember ap
    exact eq a b p p ap bp ⟨p, ⟨hp, ne_of_mem C hp, O.refl p hp⟩, O.refl p hp⟩
  obtain ⟨g, hg⟩ := cc W anti
  exact ZF.exists_compositionInjection Z I inj hg

end InfinitaryCombinatorics.Suslin
