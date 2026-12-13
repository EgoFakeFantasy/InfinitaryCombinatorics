import Decisions

/-! A cone admitting no split would generate an internal cofinal branch.
Its absence makes the regular open algebra atomless. -/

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


include C

theorem TreeCone.atomless (g : TreeCone M κ P R H Q S)
    (none : ¬ ∃ B, Branch_d M κ P R H B) : Atomless M Q S := by
  intro p hp
  apply Classical.byContradiction
  intro no
  let ρ : Env M 2 := ⟨fun i => [p,S].get i, fun _ => p⟩
  let φ : UnarySchema 2 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  obtain ⟨G, h⟩ := ZF.separation_exists_d Z φ ρ Q
  have mg t : M.mem t G ↔ M.mem t Q ∧ Entry_d M t p S :=
    (h t).trans (and_congr_right fun _ => readₛ entry_sat_l M C.1 ..)
  let σ : Env M 2 := ⟨fun i => [R,G].get i, fun _ => R⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ ancestor_m (.bound 1) (.bound 2) .newest }
  obtain ⟨B, mem⟩ := ZF.separation_exists_d Z ψ σ P
  have mb x : M.mem x B ↔ M.mem x P ∧ Ancestor_d M R G x :=
    (mem x).trans (and_congr_right fun _ => readₛ ancestor_sat_l M C.1 ..)
  refine none ⟨B, fun x hx => ((mb x).mp hx).1, ?_, ?_⟩
  · intro x hx y hy
    obtain_dep ⟨xp, r, hr, rx⟩ := (mb x).mp hx
    obtain_dep ⟨yp, s, hs, sy⟩ := (mb y).mp hy
    obtain ⟨rq, rp⟩ := (mg r).mp hr
    obtain ⟨sq, sp⟩ := (mg s).mp hs
    have cmp : Cmp_d M Q S Q r s :=
      Classical.byContradiction fun bad => no ⟨r, s, rq, sq, rp, sp, bad⟩
    obtain_dep ⟨t, tr, ts⟩ := cmp
    have tp := g.sub t tr.1
    have tx := g.tree.1.trans t r x tp (g.sub r rq) xp ((g.edge t r).mp tr.2.2).2.2 rx
    have ty := g.tree.1.trans t s y tp (g.sub s sq) yp ((g.edge t s).mp ts).2.2 sy
    exact g.tree.2.1 x y xp yp ⟨t, ⟨tp, ne_of_mem C tp, tx⟩, ty⟩
  · intro i hi
    obtain_dep ⟨t, ht, y, hy, yi, ty⟩ := g.reaches p hp i hi
    exact ⟨y, (mb y).mpr ⟨hy, t, (mg t).mpr ⟨ht.1, ht.2.2⟩, ty⟩, yi⟩

theorem treeToLine (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (tree : Tree_d M κ P R H) (cc : Ccc_d M I ω P R P)
    (none : ¬ ∃ B, Branch_d M κ P R H B) :
    ∃ X L, ContinuumOrder M X L ∧ LineCCC I ω X L ∧ ¬ SeparableOrder I ω X L := by
  obtain_dep ⟨Q, S, inh, O, ccc, sub, edge, reaches⟩ := good_cone C hw hk tree cc
  have g : TreeCone M κ P R H Q S := ⟨tree, O, inh, sub, edge, reaches⟩
  have atom := g.atomless C none
  obtain ⟨D, chain⟩ := cuts C Q S
  obtain_dep ⟨X, L, c⟩ := cutLineExists C chain
  have cont := c.continuum C O atom inh
  refine ⟨X, L, cont, c.ccc C O cont.1 ccc, ?_⟩
  rintro ⟨U, ux, small, dense⟩
  obtain_dep ⟨t, ht, dec⟩ := g.decideAll C hw hk ccc small (fun a ha => c.regular (ux a ha))
  exact c.misses C O atom ux ht dec dense

theorem SH_of_lineSH (h : LineSH I) : SH_d I := by
  obtain_dep ⟨w, hw, sep⟩ := h
  obtain ⟨k, hk⟩ := ZF.exists_hartogsNumber Z I w
  refine ⟨w, k, hw, hk, fun P R H t cc => Classical.byContradiction fun none => ?_⟩
  obtain_dep ⟨X, L, cont, ccc, ns⟩ := treeToLine C hw hk t cc none
  exact ns (sep X L cont ccc)

end InfinitaryCombinatorics.Suslin
