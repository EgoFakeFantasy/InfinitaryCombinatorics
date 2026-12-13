import Cuts

/-! Remove the top and bottom cuts. An inhabited bounded family in
the remaining line has its join strictly between those endpoints. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H Q S X L A B D U V x y z : M.Domain}


variable (O : Cond_order_d M Q S Q) (atom : Atomless M Q S)
variable (c : CutLine M Q S D X L)

include c in
theorem CutLine.chain (hx : M.mem x X) : M.mem x D := ((c.interior x).mp hx).1

include c in
theorem CutLine.regular (hx : M.mem x X) : RegularCut M Q S x := c.reg x (c.chain hx)

include c in
theorem CutLine.lt (xy : Entry_d M x y L) : Strict M x y := ((c.edge x y).mp xy).2.2

include c in
theorem CutLine.le (hx : M.mem x X) (hy : M.mem y X) (n : ¬ Entry_d M y x L) :
    Inc M x y := by
  apply Classical.byContradiction
  intro no
  exact n ((c.edge y x).mpr ⟨hy, hx, (c.comp x (c.chain hx) y (c.chain hy)).resolve_left no, no⟩)

include c C O atom in
theorem CutLine.middle (ha : M.mem A D) (hb : M.mem B D) (lt : Strict M A B) :
    ∃ t, M.mem t X ∧ Strict M A t ∧ Strict M t B := by
  obtain_dep ⟨t, ht, at', tb⟩ := c.toCutChain.dense C O atom ha hb lt
  obtain_dep ⟨x, xt, _⟩ := at'.witness
  obtain_dep ⟨y, yb, yt⟩ := tb.witness
  exact ⟨t, (c.interior t).mpr ⟨ht, ⟨x, xt⟩, y, (c.reg B hb).1 y yb, yt⟩, at', tb⟩

include c C O atom in
theorem CutLine.continuum (inh : ∃ p, M.mem p Q) : ContinuumOrder M X L := by
  obtain ⟨p, hp⟩ := inh
  obtain ⟨e, he⟩ := KP.exists_empty K
  have bot (a) : Inc M e a := fun t ht => False.elim (he t ht)
  have lo := c.closed e ⟨bot Q, fun t ht => False.elim (he t ht),
    fun t ht _ => ⟨t, ht, O.refl t ht, fun z _ _ => he z⟩⟩ (fun a _ => Or.inl (bot a))
  have hi := c.closed Q ⟨incRefl M Q, fun _ _ _ h _ => h, fun _ h n => False.elim (n h)⟩
    (fun a ha => Or.inr (c.reg a ha).1)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun x _ xx => (c.lt xx).2 (incRefl M x)
  · exact fun x hx y _ z hz xy yz => (c.edge x z).mpr ⟨hx, hz, (c.lt xy).trans (c.lt yz)⟩
  · intro x hx y hy
    by_cases xy : Entry_d M x y L
    · exact Or.inl xy
    by_cases yx : Entry_d M y x L
    · exact Or.inr (Or.inr yx)
    exact Or.inr (Or.inl (C.1.eq_of_same_members x y (fun t =>
      ⟨c.le hx hy yx t, c.le hy hx xy t⟩)))
  · intro x hx y hy xy
    obtain_dep ⟨z, hz, xz, zy⟩ := c.middle C O atom (c.chain hx) (c.chain hy) (c.lt xy)
    exact ⟨z, hz, (c.edge x z).mpr ⟨hx, hz, xz⟩, (c.edge z y).mpr ⟨hz, hy, zy⟩⟩
  · obtain_dep ⟨t, ht, _⟩ := c.middle C O atom lo hi ⟨bot Q, fun qe => he p (qe p hp)⟩
    exact ⟨t, ht⟩
  · intro x hx
    obtain_dep ⟨xd, ⟨a, ax⟩, b, bq, bx⟩ := (c.interior x).mp hx
    obtain_dep ⟨l, hl, _, lx⟩ := c.middle C O atom lo xd ⟨bot x, fun xe => he a (xe a ax)⟩
    obtain_dep ⟨r, hr, xr, _⟩ := c.middle C O atom xd hi
      ⟨(c.reg x xd).1, fun qx => bx (qx b bq)⟩
    exact ⟨⟨l, hl, (c.edge l x).mpr ⟨hl, hx, lx⟩⟩, r, hr, (c.edge x r).mpr ⟨hx, hr, xr⟩⟩
  rintro U sub ⟨a, ha⟩ ⟨b, hb, ub⟩
  obtain_dep ⟨t, ht, upper, least, _⟩ := c.toCutChain.join C O
    (U := U) (fun x hx => c.chain (sub x hx))
  have bound z (hz : M.mem z X) (h : UpperCut M L U z) : Inc M t z :=
    least z (c.chain hz) (fun y hy => c.le (sub y hy) hz (h y hy))
  obtain_dep ⟨x, xa⟩ := ((c.interior a).mp (sub a ha)).2.1
  obtain_dep ⟨y, yq, yb⟩ := ((c.interior b).mp hb).2.2
  exact ⟨t, (c.interior t).mpr ⟨ht, ⟨x, upper a ha x xa⟩, y, yq, fun yt => yb (bound b hb ub y yt)⟩,
    fun x hx tx => (c.lt tx).2 (upper x hx), fun z hz h zt => (c.lt zt).2 (bound z hz h)⟩

end InfinitaryCombinatorics.Suslin
