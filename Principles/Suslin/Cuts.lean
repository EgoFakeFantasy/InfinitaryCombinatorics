import RegularOpen

/-! A maximal inclusion chain of regular opens contains all its joins and
meets. Its interior is dense when the forcing order is atomless. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})
set_predicate InAll[M] / inAll_m (D x) in M := ⟪∀ a ∈ D, x ∈ a⟫
set_predicate ProperIncl[M] / properIncl_m (a b) in M := ⟪Inc(a, b) ∧ ¬ Inc(b, a)⟫
end

structure CutChain (M : Structure.{u}) (Q S D : M.Domain) : Prop where
  reg : ∀ a, M.mem a D → RegularCut M Q S a
  comp : ∀ a, M.mem a D → ∀ b, M.mem b D → Inc M a b ∨ Inc M b a
  closed : ∀ a, RegularCut M Q S a → (∀ b, M.mem b D → Inc M a b ∨ Inc M b a) → M.mem a D

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H Q S X L A B D U V x y z : M.Domain}


include C in
theorem cuts (Q S : M.Domain) : ∃ D, CutChain M Q S D := by
  obtain ⟨pow, power⟩ := ZF.exists_powerSet Z Q
  let ρ : Env M 2 := ⟨fun i => [Q,S].get i, fun _ => Q⟩
  let φ : UnarySchema 2 := {
    code := closedₛ regularCut_m (.bound 1) (.bound 2) .newest }
  obtain ⟨W, mem⟩ := ZF.separation_exists_d Z φ ρ pow
  have pool a : M.mem a W ↔ RegularCut M Q S a := by
    have iff : M.mem a W ↔ M.mem a pow ∧ RegularCut M Q S a :=
      (mem a).trans (and_congr_right fun _ => readₛ regularCut_sat_l M C.1 ..)
    exact iff.trans ⟨And.right, fun h => ⟨(power a).mpr h.1, h⟩⟩
  obtain_dep ⟨D, hd, comp, maximal⟩ := maxChain C W
  exact ⟨D, fun a ha => (pool a).mp (hd a ha), comp, fun a r => maximal a ((pool a).mpr r)⟩

variable (O : Cond_order_d M Q S Q) (c : CutChain M Q S D)

include C O c in
theorem CutChain.join (u : Inc M U D) :
    ∃ A, M.mem A D ∧ (∀ a, M.mem a U → Inc M a A) ∧
      (∀ B, M.mem B D → (∀ a, M.mem a U → Inc M a B) → Inc M A B) ∧
      ∀ p, M.mem p Q → (∀ a, M.mem a U → Avoid M Q S a p) → Avoid M Q S A p := by
  obtain ⟨W, hw⟩ := KP.exists_union K U
  have sub : Inc M W Q := by
    intro t ht
    obtain_dep ⟨a, ha, ta⟩ := (hw t).mp ht
    exact (c.reg a (u a ha)).1 t ta
  have down x (hx : M.mem x W) y (hy : M.mem y Q) (yx : Entry_d M y x S) : M.mem y W := by
    obtain_dep ⟨a, ha, xa⟩ := (hw x).mp hx
    exact (hw y).mpr ⟨a, ha, (c.reg a (u a ha)).2.1 x xa y hy yx⟩
  obtain_dep ⟨A, ra, wa, least, av⟩ := regularize C O sub down
  have upper a (ha : M.mem a U) : Inc M a A := fun t ht => wa t ((hw t).mpr ⟨a, ha, ht⟩)
  have lub B (hb : M.mem B D) (h : ∀ a, M.mem a U → Inc M a B) : Inc M A B := by
    refine least B (c.reg B hb) (fun t ht => ?_)
    obtain_dep ⟨a, ha, ta⟩ := (hw t).mp ht
    exact h a ha t ta
  refine ⟨A, c.closed A ra ?_, upper, lub, ?_⟩
  · intro b hb
    by_cases ba : Inc M b A
    · exact Or.inr ba
    exact Or.inl (lub b hb (fun a ha => (c.comp a (u a ha) b hb).resolve_right
      (fun h => ba (h.trans (upper a ha)))))
  intro p hp miss
  refine av p hp (fun t ht tp tw => ?_)
  obtain_dep ⟨a, ha, ta⟩ := (hw t).mp tw
  exact miss a ha t ht tp ta

include C c in
theorem CutChain.meet (u : Inc M U D) :
    ∃ A, M.mem A D ∧ (∀ a, M.mem a U → Inc M A a) ∧
      ∀ x, M.mem x Q → (∀ a, M.mem a U → M.mem x a) → M.mem x A := by
  let ρ : Env M 1 := ⟨fun i => [U].get i, fun _ => U⟩
  let φ : UnarySchema 1 := {
    code := closedₛ inAll_m (.bound 1) .newest }
  obtain ⟨A, h⟩ := ZF.separation_exists_d Z φ ρ Q
  have mem t : M.mem t A ↔ M.mem t Q ∧ InAll M U t :=
    (h t).trans (and_congr_right fun _ => readₛ inAll_sat_l M ..)
  have lower a (ha : M.mem a U) : Inc M A a := fun t ht => ((mem t).mp ht).2 a ha
  have ra : RegularCut M Q S A := by
    refine ⟨fun t ht => ((mem t).mp ht).1, ?_, ?_⟩
    · exact fun x hx y hy yx => (mem y).mpr ⟨hy, fun a ha =>
        (c.reg a (u a ha)).2.1 x (lower a ha x hx) y hy yx⟩
    intro x hx n
    apply Classical.byContradiction
    intro no
    refine n ((mem x).mpr ⟨hx, fun a ha => (c.reg a (u a ha)).force hx ?_⟩)
    intro y hy yx
    apply Classical.byContradiction
    exact fun none => no ⟨y, hy, yx, fun z hz zy za => none ⟨z, hz, zy, lower a ha z za⟩⟩
  refine ⟨A, c.closed A ra ?_, lower, fun t ht all => (mem t).mpr ⟨ht, all⟩⟩
  intro b hb
  by_cases ab : Inc M A b
  · exact Or.inl ab
  refine Or.inr (fun t ht => (mem t).mpr ⟨(c.reg b hb).1 t ht, fun a ha => ?_⟩)
  exact ((c.comp b hb a (u a ha)).resolve_right (fun h => ab ((lower a ha).trans h))) t ht

include C O c in
theorem CutChain.dense (atom : Atomless M Q S) (ha : M.mem A D) (hb : M.mem B D)
    (ab : Strict M A B) : ∃ d, M.mem d D ∧ Strict M A d ∧ Strict M d B := by
  obtain_dep ⟨d, rd, ad, db⟩ := splitCut C O atom (c.reg A ha) (c.reg B hb) ab
  apply Classical.byContradiction
  intro no
  refine no ⟨d, c.closed d rd ?_, ad, db⟩
  intro t ht
  by_cases ta : Inc M t A
  · exact Or.inr (ta.trans ad.1)
  by_cases bt : Inc M B t
  · exact Or.inl (db.1.trans bt)
  exact False.elim (no ⟨t, ht, ⟨(c.comp A ha t ht).resolve_right ta, ta⟩,
    (c.comp t ht B hb).resolve_right bt, bt⟩)

structure CutLine (M : Structure.{u}) (Q S D X L : M.Domain) : Prop extends CutChain M Q S D where
  interior : ∀ a, M.mem a X ↔ M.mem a D ∧ ProperCut M Q a
  edge : ∀ a b, Entry_d M a b L ↔ M.mem a X ∧ M.mem b X ∧ Strict M a b

include C c in
theorem cutLineExists : ∃ X L, CutLine M Q S D X L := by
  let ρ : Env M 1 := ⟨fun i => [Q].get i, fun _ => Q⟩
  let φ : UnarySchema 1 := {
    code := closedₛ properCut_m (.bound 1) .newest }
  obtain ⟨X, h⟩ := ZF.separation_exists_d Z φ ρ D
  have mem a : M.mem a X ↔ M.mem a D ∧ ProperCut M Q a :=
    (h a).trans (and_congr_right fun _ => readₛ properCut_sat_l M ..)
  let σ : Env M 0 := ⟨Fin.elim0, fun _ => Q⟩
  let ψ : BinarySchema 0 := { code := closedₛ properIncl_m (.bound 1) .newest }
  obtain_dep ⟨L, _, rel⟩ := ZF.exists_setRelationOn_of_denote Z I ψ σ X
  have sat a b : ψ.denote σ a b ↔ ProperIncl M a b := readₛ properIncl_sat_l M ..
  exact ⟨X, L, c, mem, fun a b => (rel a b).trans
    (and_congr_right fun _ => and_congr_right fun _ => sat a b)⟩

end InfinitaryCombinatorics.Suslin
