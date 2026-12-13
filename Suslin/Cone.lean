import Tree

/-! Find a cone where the sets of extensions of each level are dense. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H : M.Domain}
include C

theorem ne_of_mem {x y : M.Domain} (h : M.mem x y) : x ≠ y :=
  fun eq => KP.mem_irrefl_d K y (eq ▸ h)

/-- Choose one missed level per member of a countable antichain.
Both the choice function and the strict bound belong to the model. -/
theorem missed_bound (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    {A : M.Domain} (small : M.CardinalLessOrEqual I A ω)
    (miss : ∀ a, M.mem a A → Bounded_d M κ P R H a) :
    ∃ β, M.mem β κ ∧ ∀ a, M.mem a A → ∃ i, M.mem i β ∧ Miss_d M P R H a i := by
  let ρ : Env M 3 := ⟨fun i => [P,R,H].get i, fun _ => P⟩
  let φ : BinarySchema 3 :=
    { code := closedₛ miss_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat a i : φ.denote ρ a i ↔ Miss_d M P R H a i := readₛ miss_sat_l M C.1 ..
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ (X := A) (Y := κ)
    (fun a ha => (miss a ha).imp fun i hi => ⟨hi.1, (sat a i).mpr hi.2⟩)
  obtain ⟨g, hg⟩ := ZF.exists_identityBijection Z I ω
  have wc := ZF.omega_cardinal_l I Z hw
  have wk := (hk.2 ω wc.1).mpr ⟨g, hg.1⟩
  have reg := ZFC.hartogs_regular_l I C hw ⟨wc, g, hg.1⟩ hk
  obtain_dep ⟨β, hb, bound⟩ := ZF.ord_range_bound_l I Z reg wk small fn
  exact ⟨β, hb, fun a ha => (bound.2.2 a ha).imp fun i hi =>
    ⟨hi.1, (sat a i).mp (spec a i hi.2)⟩⟩

theorem good_node (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (T : Tree_d M κ P R H) (cc : Ccc_d M I ω P R P) :
    ∃ p, M.mem p P ∧ ∀ x, M.mem x P → Entry_d M x p R → ¬ Bounded_d M κ P R H x := by
  let ρ : Env M 4 := ⟨fun i => [κ,P,R,H].get i, fun _ => P⟩
  let φ : UnarySchema 4 :=
    { code := closedₛ bounded_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  obtain ⟨D, mem⟩ := ZF.separation_exists_d Z φ ρ P
  have md x : M.mem x D ↔ M.mem x P ∧ Bounded_d M κ P R H x :=
    (mem x).trans (and_congr_right fun _ => readₛ bounded_sat_l M C.1 ..)
  obtain_dep ⟨A, sub, anti, maximal⟩ := antichain_subset_l C T.1 D
  obtain_dep ⟨β, hb, bound⟩ := missed_bound C hw hk (cc A anti)
    (fun a ha => ((md a).mp (sub a ha)).2)
  obtain_dep ⟨p, hp, level⟩ := T.2.2.1 β hb
  refine ⟨p, hp, fun x hx xp bad => ?_⟩
  obtain_dep ⟨a, ha, t, tx, ta⟩ :=
    maximal x ((md x).mpr ⟨hx, bad⟩) hx (ne_of_mem C hx)
  obtain_dep ⟨i, hi, miss⟩ := bound a ha
  obtain_dep ⟨y, hy, py, yi⟩ := T.2.2.2.2.1 β hb i hi p hp level
  have tp := T.1.trans t x p tx.1 hx hp tx.2.2 xp
  exact miss y hy yi ⟨t, ⟨tx.1, tx.2.1, ta⟩, T.1.trans t p y tx.1 hp hy tp py⟩

/-- Restrict the order to an actual internal cone. A common extension of
two cone members is still in the cone, so ccc is inherited. -/
theorem good_cone (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (T : Tree_d M κ P R H) (cc : Ccc_d M I ω P R P) :
    ∃ Q S, (∃ p, M.mem p Q) ∧ Cond_order_d M Q S Q ∧ Ccc_d M I ω Q S Q ∧
      M.MemberSubset Q P ∧
      (∀ x y, Entry_d M x y S ↔ M.mem x Q ∧ M.mem y Q ∧ Entry_d M x y R) ∧
      ∀ x, M.mem x Q → ∀ i, M.mem i κ →
        ∃ t, Below_d M Q S Q t x ∧ ∃ y, M.mem y P ∧ Entry_d M y i H ∧ Entry_d M t y R := by
  classical
  obtain_dep ⟨p, hp, good⟩ := good_node C hw hk T cc
  let ρ : Env M 2 := ⟨fun i => [p,R].get i, fun _ => p⟩
  let φ : UnarySchema 2 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  obtain ⟨Q, mem⟩ := ZF.separation_exists_d Z φ ρ P
  have mq x : M.mem x Q ↔ M.mem x P ∧ Entry_d M x p R :=
    (mem x).trans (and_congr_right fun _ => readₛ entry_sat_l M C.1 ..)
  have sub : M.MemberSubset Q P := fun x hx => ((mq x).mp hx).1
  have pre : Preord_d M Q R :=
    ⟨fun x hx => T.1.refl x (sub x hx),
     fun x y z hx hy hz => T.1.trans x y z (sub x hx) (sub y hy) (sub z hz)⟩
  obtain_dep ⟨S, edge, order, _⟩ := preord_order_l Z pre
  have down {x t} (hx : M.mem x Q) (tx : Below_d M P R P t x) : Below_d M Q S Q t x := by
    have ht := (mq t).mpr ⟨tx.1, T.1.trans t x p tx.1 (sub x hx) hp tx.2.2 ((mq x).mp hx).2⟩
    exact ⟨ht, ne_of_mem C ht, (edge t x).mpr ⟨ht, hx, tx.2.2⟩⟩
  refine ⟨Q, S, ⟨p, (mq p).mpr ⟨hp, T.1.refl p hp⟩⟩, order, ?_, sub, edge, ?_⟩
  · intro A hA
    have incl x hx := sub x (hA.1 x hx).1
    refine cc A ⟨fun x hx => ⟨incl x hx, ne_of_mem C (incl x hx)⟩, ?_⟩
    rintro x y hx hy ⟨t, tx, ty⟩
    have d := down (hA.1 x hx).1 tx
    exact hA.2 x y hx hy ⟨t, d, (edge t y).mpr ⟨d.1, (hA.1 y hy).1, ty⟩⟩
  · intro x hx i hi
    apply Classical.byContradiction
    intro none
    refine good x (sub x hx) ((mq x).mp hx).2 ⟨i, hi, ?_⟩
    rintro y hy yi ⟨t, tx, ty⟩
    exact none ⟨t, down hx tx, y, hy, yi, ty⟩

end InfinitaryCombinatorics.Suslin
