import MillerReaping
import MillerSuccessor

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate MonoSet_d / monoSet_m (Y X) in M :=
  ⟪(∀ x ∈ X, x ∈ Y) ∨ (∀ x ∈ X, ¬ x ∈ Y)⟫

variable (M : Structure.{u}) in
set_predicate TailSub_d / tailSub_m (ω X Y) in M :=
  ⟪∃ n ∈ ω, ∀ x ∈ X, n ∈ x → x ∈ Y⟫

/- A base of infinite sets closed under common refinements past
finite bounds. The countable lower bounds are only modulo finite. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate PBase_d / pBase_m (ω D) in M using I :=
  ⟪(∀ X ∈ D, infiniteReal_sat_l(ω, X)) ∧
    (∀ Y, Y ⊆ ω → ∃ X ∈ D, monoSet_sat_l(Y, X)) ∧
    (∀ X ∈ D, ∀ Y ∈ D, ∀ k ∈ ω, ∃ V ∈ D, V ⊆ X ∧ V ⊆ Y ∧ ∀ x ∈ V, k ∈ x) ∧
    (∀ L, L ⊆ D → Formula.satisfies_cardinalLessOrEqual_iff(L, ω) →
      ∃ B ∈ D, ∀ Y ∈ L, tailSub_sat_l(ω, B, Y))⟫

variable {ω D : M.Domain}

theorem PBase_d.reaping (hw : M.IsOmega ω) (base : PBase_d pairs ω D) :
    ReapingFamily M ω D := by
  refine ⟨base.1, fun Y sub => ?_⟩
  obtain_dep ⟨X, xd, mono⟩ := base.2.1 Y sub
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  refine ⟨X, xd, fun split => ?_⟩
  obtain_dep ⟨⟨a, ha, _, ay⟩, b, hb, _, by'⟩ := split o ho
  exact mono.elim (fun yes => by' (yes b hb)) (fun no => no a ha ay)

theorem PBase_d.common (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    {L} (size : M.CardinalLessOrEqual pairs L ω) (real : ∀ Y, M.mem Y L → M.MemberSubset Y ω) :
    ∃ B, M.mem B D ∧ ∀ Y, M.mem Y L → ∃ n, M.mem n ω ∧
      ((∀ m, M.mem m B → M.mem n m → M.mem m Y) ∨
       (∀ m, M.mem m B → M.mem n m → ¬ M.mem m Y)) := by
  let η := Definable.nilEnv L
  let φ : BinarySchema 0 := { code := closedₛ monoSet_m (.bound 1) .newest }
  have law Y X : φ.denote η Y X ↔ MonoSet_d M Y X :=
    readₛ monoSet_sat_l M ((η.push Y).push X) (.bound 1) .newest
  obtain_dep ⟨F, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := L) (Y := D) (by
    intro Y hy
    obtain_dep ⟨X, xd, mono⟩ := base.2.1 Y (real Y hy)
    exact ⟨X, xd, (law Y X).mpr mono⟩)
  obtain_dep ⟨R, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset R D := fun X hx =>
    ((ran X).mp hx).elim (fun _ yx => fn.output_mem_of_pairMember yx)
  obtain_dep ⟨B, bd, lb⟩ := base.2.2.2 R sub (small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran)
  refine ⟨B, bd, fun Y hy => ?_⟩
  obtain_dep ⟨X, _, yx⟩ := fn.2.2 Y hy
  obtain_dep ⟨n, hn, tail⟩ := lb X ((ran X).mpr ⟨Y, yx⟩)
  exact ⟨n, hn, ((law Y X).mp (pick Y X yx)).imp
    (fun yes x hx nx => yes x (tail x hx nx)) (fun no x hx nx => no x (tail x hx nx))⟩

variable (M : Structure.{u}) in
set_predicate NearPoint_d / nearPoint_m (X f b i z) in M :=
  ⟪z ∈ X ∧ i ∈ z ∧ (b ∈ i → ∃ a, entry_sat_l(i, a, f) ∧ ¬ a ∈ z)⟫

/-- A base member homogeneous for the interval cutter leaves arbitrarily
late gaps. No assumption that the ultrafilter is rapid is needed. -/
theorem PBase_d.reservoir (hw : M.IsOmega ω) (base : PBase_d pairs ω D) :
    Miller.Reservoir pairs ω D := by
  refine ⟨base.1, fun _ size real => PBase_d.common Z hw base size real, fun B bd k hk f fn => ?_⟩
  have big : InfiniteReal_d M ω ω := by
    refine ⟨fun _ h => h, fun n hn => ?_⟩
    obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
    exact ⟨m, hm, succ.predecessor_mem⟩
  obtain_dep ⟨u, fu, up⟩ := later_point Z big
  obtain_dep ⟨g, hg, comp⟩ := ZF.exists_compositionFunction zf pairs fn fu
  obtain_dep ⟨Y, sub, split⟩ := cutter Z hw hg
  obtain_dep ⟨C, cd, mono⟩ := base.2.1 Y sub
  obtain_dep ⟨X, xd, xb, xc, tail⟩ := base.2.2.1 B bd C cd k hk
  refine ⟨X, xd, xb, tail, fun b hb => ?_⟩
  apply Classical.byContradiction
  intro fail
  let η := (((Definable.nilEnv X).push X).push f).push b
  let φ : BinarySchema 3 := {
    code := closedₛ nearPoint_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i z : φ.denote η i z ↔ NearPoint_d M X f b i z :=
    readₛ nearPoint_sat_l M Z.1 ((η.push i).push z) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have inf := base.1 X xd
  obtain_dep ⟨h, hh, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := ω) (by
    intro i hi
    by_cases bi : M.mem b i
    · apply Classical.byContradiction
      intro bad
      apply fail
      refine ⟨i, hi, bi, fun z hz iz a ia => ?_⟩
      exact Classical.byContradiction (fun no => bad ⟨z, inf.1 z hz,
        (law i z).mpr ⟨hz, iz, fun _ => ⟨a, ia, no⟩⟩⟩)
    obtain_dep ⟨z, hz, iz⟩ := inf.2 i hi
    exact ⟨z, inf.1 z hz, (law i z).mpr ⟨hz, iz, fun h => (bi h).elim⟩⟩)
  have hit i z iz := (law i z).mp (pick i z iz)
  have strict : Strict_d M ω h g := by
    refine ⟨b, hb, fun i hi bi z y iz iy => ?_⟩
    obtain_dep ⟨a, ia, no⟩ := (hit i z iz).2.2 bi
    obtain_dep ⟨_, c, ic, cy⟩ := (comp i y).mp iy
    have same := fn.1.2 i c a ic ia
    subst c
    have ord := hw.isOrdinal kp
    rcases ord.wellOrder.linear.compare z (hh.output_mem_of_pairMember iz) a
        (fn.output_mem_of_pairMember ia) with eq | za | az
    · exact (Z.1.eq_of_same_members z a eq).symm ▸ (up a y cy).1
    · exact (ord.mem (hg.output_mem_of_pairMember iy)).transitive a (up a y cy).1 z za
    exact (no az).elim
  obtain_dep ⟨⟨z, hz, _, zy⟩, v, hv, _, vy⟩ := split h X hh strict
    (fun i z iz => ⟨(hit i z iz).2.1, (hit i z iz).1⟩) b hb
  exact mono.elim (fun yes => vy (yes v (xc v hv))) (fun no => no z (xc z hz) zy)

end InfinitaryCombinatorics.CountableSupport
