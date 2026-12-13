import Gaps

/-! Choose one live point in each gap by a single internal selector.
The recursion uses the range of the restricted sequence at limit stages too. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate Mark[M] / mark_m (F i x) in M :=
  ⟪∃ r, entry_sat_l(i, r, F) ∧ x ∈ r⟫

set_predicate Seen[M] / seen_m (F x) in M :=
  ⟪∃ i, Mark(F, i, x)⟫

set_predicate Before[M] / before_m (F i U) in M :=
  ⟪∀ x, x ∈ U ↔ ∃ j ∈ i, Mark(F, j, x)⟫

set_predicate MarkStep[M] / markStep_m (X L G f r) in M :=
  ⟪∃ U, (∀ x, x ∈ U ↔ (x ∈ X ∧ Seen(f, x))) ∧
    ∀ x, x ∈ r ↔ (x ∈ X ∧ Selected(X, L, U, G, x))⟫

set_predicate Peer[M] / peer_m (X L U x y) in M :=
  ⟪Live(X, L, U, y) ∧ SameCut(L, U, x, y)⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}
include C

theorem gapClassExists (X L U x : M.Domain) : ∃ T, GapClass M X L U x T := by
  let ρ : Env M 4 := ⟨fun i => [X,L,U,x].get i, fun _ => X⟩
  let φ : UnarySchema 4 := {
    code := closedₛ peer_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  obtain ⟨T, h⟩ := ZF.separation_exists_d Z φ ρ X
  exact ⟨T, fun y => (h y).trans (and_congr_right fun _ => readₛ peer_sat_l M C.1 ..)⟩

theorem markSequence (X L G : M.Domain) (ord : M.IsOrdinal κ) :
    ∃ F, ∀ i, M.mem i κ → ∃ U, Before M F i U ∧
      ∀ x, Mark M F i x ↔ M.mem x X ∧ Selected M X L U G x := by
  let ρ : Env M 3 := ⟨fun i => [X,L,G].get i, fun _ => X⟩
  let φ : BinarySchema 3 := {
    code := closedₛ markStep_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat f r : φ.denote ρ f r ↔ MarkStep M X L G f r := readₛ markStep_sat_l M C.1 ..
  have funStep : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro f _
    let σ : Env M 1 := ⟨fun i => [f].get i, fun _ => f⟩
    let ψ : UnarySchema 1 := {
      code := closedₛ seen_m (.bound 1) .newest }
    obtain ⟨U, h⟩ := ZF.separation_exists_d Z ψ σ X
    have old x : M.mem x U ↔ M.mem x X ∧ Seen M f x :=
      (h x).trans (and_congr_right fun _ => readₛ seen_sat_l M C.1 ..)
    let τ : Env M 4 := ⟨fun i => [X,L,U,G].get i, fun _ => X⟩
    let χ : UnarySchema 4 := {
      code := closedₛ selected_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
    obtain ⟨r, mem⟩ := ZF.separation_exists_d Z χ τ X
    have row x : M.mem x r ↔ M.mem x X ∧ Selected M X L U G x :=
      (mem x).trans (and_congr_right fun _ => readₛ selected_sat_l M C.1 ..)
    refine ⟨r, (sat f r).mpr ⟨U, old, row⟩, fun s hs => ?_⟩
    obtain_dep ⟨V, hv, hrow⟩ := (sat f s).mp hs
    have eq := C.1.eq_of_same_members V U (fun x => (hv x).trans (old x).symm)
    subst V
    exact C.1.eq_of_same_members s r (fun x => (hrow x).trans (row x).symm)
  obtain_dep ⟨F, seq, rule⟩ := ZF.recursiveSequence_exists Z I ρ φ funStep ord
  have step j (hj : M.mem j κ) :
      ∃ U, (∀ x, M.mem x U ↔ M.mem x X ∧ ∃ k, M.mem k j ∧ Mark M F k x) ∧
        ∀ x, Mark M F j x ↔ M.mem x X ∧ Selected M X L U G x := by
    obtain ⟨r, hr⟩ := (seq.2.2 j).mp hj
    obtain_dep ⟨f, rest, run⟩ := rule j hj r hr
    obtain_dep ⟨U, old, row⟩ := (sat f r).mp run
    have edge k s : Entry_d M k s f ↔ M.mem k j ∧ Entry_d M k s F := rest.2 k s
    refine ⟨U, fun x => (old x).trans (and_congr_right fun _ => ?_), fun x => ?_⟩
    · constructor
      · rintro ⟨k, s, e, xs⟩
        exact ⟨k, ((edge k s).mp e).1, s, ((edge k s).mp e).2, xs⟩
      · rintro ⟨k, kj, s, e, xs⟩
        exact ⟨k, s, (edge k s).mpr ⟨kj, e⟩, xs⟩
    · refine Iff.trans ?_ (row x)
      constructor
      · rintro ⟨s, e, xs⟩
        exact seq.2.1.2 j s r e hr ▸ xs
      · exact fun hx => ⟨r, hr, hx⟩
  refine ⟨F, fun i hi => ?_⟩
  obtain_dep ⟨U, old, row⟩ := step i hi
  refine ⟨U, fun x => (old x).trans ⟨And.right, fun h => ⟨?_, h⟩⟩, row⟩
  obtain_dep ⟨k, ki, kx⟩ := h
  obtain_dep ⟨_, _, krow⟩ := step k (ord.transitive i hi k ki)
  exact ((krow x).mp kx).1

/-- The three properties needed for the tree order. -/
structure Marking (M : Structure.{u}) (X L F κ : M.Domain) : Prop where
  past : ∀ i, M.mem i κ → ∃ U, Before M F i U
  live : ∀ i, M.mem i κ → ∀ U, Before M F i U → ∀ x, Mark M F i x →
    M.mem x X ∧ Live M X L U x
  covers : ∀ i, M.mem i κ → ∀ U, Before M F i U → ∀ x, M.mem x X → Live M X L U x →
    ∃ y, Mark M F i y ∧ SameCut M L U x y ∧
      ∀ z, Mark M F i z → SameCut M L U x z → z = y

theorem marking (X L : M.Domain) (ord : M.IsOrdinal κ) : ∃ F, Marking M X L F κ := by
  obtain_dep ⟨G, sel⟩ := ZFC.selector_l C I X
  obtain ⟨F, h⟩ := markSequence C X L G ord
  have spec i (hi : M.mem i κ) U (hu : Before M F i U) x :
      Mark M F i x ↔ M.mem x X ∧ Selected M X L U G x := by
    obtain_dep ⟨V, hv, row⟩ := h i hi
    have eq := C.1.eq_of_same_members V U (fun y => (hv y).trans (hu y).symm)
    subst V
    exact row x
  refine ⟨F, fun i hi => (h i hi).imp fun _ => And.left, fun i hi U hu x hx => ?_, ?_⟩
  · have p := (spec i hi U hu x).mp hx
    exact ⟨p.1, p.2.1⟩
  intro i hi U hu x hx lx
  obtain ⟨T, ht⟩ := gapClassExists C X L U x
  have same y (xy : SameCut M L U x y) : GapClass M X L U y T :=
    fun z => (ht z).trans (and_congr_right fun _ => and_congr_right fun _ =>
      ⟨xy.symm.trans, xy.trans⟩)
  obtain_dep ⟨y, hy, gy, uniq⟩ := sel T (fun z hz => ((ht z).mp hz).1)
    ⟨x, (ht x).mpr ⟨hx, lx, fun _ _ => Iff.rfl⟩⟩
  obtain_dep ⟨yx, ly, xy⟩ := (ht y).mp hy
  refine ⟨y, (spec i hi U hu y).mpr ⟨yx, ly, T, same y xy, gy⟩, xy, fun z hz xz => ?_⟩
  obtain_dep ⟨zx, lz, S, hs, gz⟩ := (spec i hi U hu z).mp hz
  have eq := C.1.eq_of_same_members S T (fun t => (hs t).trans (same z xz t).symm)
  subst S
  exact uniq z ((ht z).mpr ⟨zx, lz, xz⟩) gz

end InfinitaryCombinatorics.Suslin
