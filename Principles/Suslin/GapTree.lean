import Marks

/-! The gap tree. A node is the actual point selected in an open gap.
Its descendants are precisely the marks still interior to that gap. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate InGap[M] / inGap_m (κ X L F x z) in M :=
  ⟪∃ i ∈ κ, Mark(F, i, x) ∧ ∃ U, Before(F, i, U) ∧
    Live(X, L, U, z) ∧ SameCut(L, U, x, z)⟫

set_predicate MarkHeight[M] / markHeight_m (κ F x i) in M :=
  ⟪i ∈ κ ∧ Mark(F, i, x)⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}


variable {P R H : M.Domain}
theorem Before.mono (hi : Before M F i U) (hj : Before M F j V)
    (ord : M.IsOrdinal j) (ij : M.mem i j) : M.MemberSubset U V := by
  intro t ht
  obtain_dep ⟨k, ki, kt⟩ := (hi t).mp ht
  exact (hj t).mpr ⟨k, ord.transitive i ij k ki, kt⟩

variable (o : DenseOrder M X L) (ord : M.IsOrdinal κ) (m : Marking M X L F κ)

include m in
theorem Marking.point (hi : M.mem i κ) (xi : Mark M F i x) : M.mem x X := by
  obtain ⟨U, hu⟩ := m.past i hi
  exact (m.live i hi U hu x xi).1

include m ord in
theorem Marking.sub (hi : M.mem i κ) (hu : Before M F i U) : M.MemberSubset U X := by
  intro t ht
  obtain_dep ⟨k, ki, kt⟩ := (hu t).mp ht
  exact m.point (ord.transitive i hi k ki) kt

include m in
theorem Marking.uniqueAt (hi : M.mem i κ) (hu : Before M F i U)
    (xi : Mark M F i x) (yi : Mark M F i y) (xy : SameCut M L U x y) : x = y := by
  obtain ⟨hx, lx⟩ := m.live i hi U hu x xi
  obtain_dep ⟨t, _, _, un⟩ := m.covers i hi U hu x hx lx
  exact (un x xi (fun _ _ => Iff.rfl)).trans (un y yi xy).symm

include m ord o C in
theorem Marking.unique (hi : M.mem i κ) (hj : M.mem j κ)
    (xi : Mark M F i x) (xj : Mark M F j x) : i = j := by
  rcases ord.wellOrder.linear.compare i hi j hj with eq | ij | ji
  · exact C.1.eq_of_same_members i j eq
  · obtain ⟨V, hv⟩ := m.past j hj
    exact False.elim ((m.live j hj V hv x xj).2.fresh o (m.point hi xi) ((hv x).mpr ⟨i, ij, xi⟩))
  · obtain ⟨U, hu⟩ := m.past i hi
    exact False.elim ((m.live i hi U hu x xi).2.fresh o (m.point hj xj) ((hu x).mpr ⟨j, ji, xj⟩))

include m ord o C in
theorem gapRead (hi : M.mem i κ) (hu : Before M F i U) (xi : Mark M F i x)
    (g : InGap M κ X L F x z) : Live M X L U z ∧ SameCut M L U x z := by
  obtain_dep ⟨j, hj, xj, V, hv, h⟩ := g
  have eq := m.unique C o ord hi hj xi xj
  subst j
  have e := C.1.eq_of_same_members V U (fun t => (hv t).trans (hu t).symm)
  subst V
  exact h

include m ord o C in
theorem gapLater (hi : M.mem i κ) (hj : M.mem j κ) (xi : Mark M F i x)
    (yj : Mark M F j y) (xy : InGap M κ X L F x y) :
    M.mem i j ∨ (y = x ∧ j = i) := by
  obtain_dep ⟨k, hk, xk, U, hu, ly, cut⟩ := xy
  have eq := m.unique C o ord hi hk xi xk
  subst k
  rcases ord.wellOrder.linear.compare i hi j hj with e | ij | ji
  · have := C.1.eq_of_same_members i j e
    subst j
    exact Or.inr ⟨(m.uniqueAt hi hu xi yj cut).symm, rfl⟩
  · exact Or.inl ij
  · exact False.elim (ly.fresh o (m.point hj yj) ((hu y).mpr ⟨j, ji, yj⟩))

include m ord o C in
theorem gapOverlap (hi : M.mem i κ) (hj : M.mem j κ) (xi : Mark M F i x)
    (yj : Mark M F j y) (xz : InGap M κ X L F x z) (yz : InGap M κ X L F y z)
    (le : i = j ∨ M.mem i j) : InGap M κ X L F x y := by
  obtain ⟨U, hu⟩ := m.past i hi
  have a := (gapRead C o ord m hi hu xi xz).2
  refine ⟨i, hi, xi, U, hu, ?_⟩
  rcases le with rfl | ij
  · exact ⟨(m.live i hi U hu y yj).2, a.trans (gapRead C o ord m hi hu yj yz).2.symm⟩
  obtain ⟨V, hv⟩ := m.past j hj
  have s := hu.mono hv (ord.mem hj) ij
  exact ⟨(m.live j hj V hv y yj).2.restrict s,
    a.trans (((gapRead C o ord m hj hv yj yz).2.restrict s).symm)⟩

include m ord o C in
theorem gapSmall (cc : LineCCC I ω X L)
    (marks : ∀ x, M.mem x A → ∃ i, M.mem i κ ∧ Mark M F i x)
    (anti : ∀ x, M.mem x A → ∀ y, M.mem y A → InGap M κ X L F x y → x = y) :
    M.CardinalLessOrEqual I A ω := by
  let ρ : Env M 4 := ⟨fun i => [κ,X,L,F].get i, fun _ => κ⟩
  let φ : BinarySchema 4 := {
    code := closedₛ inGap_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  obtain ⟨G, hg⟩ := rowsOn C φ ρ A X
  have mem x (hx : M.mem x A) z (hz : M.mem z X) : Entry_d M x z G ↔ InGap M κ X L F x z :=
    (hg x hx z hz).trans (by exact readₛ inGap_sat_l M C.1 ..)
  refine cc A G (fun x hx => ?_) ?_
  · obtain_dep ⟨i, hi, xi⟩ := marks x hx
    obtain ⟨U, hu⟩ := m.past i hi
    obtain_dep ⟨px, a, ha, b, hb, ax, xb, xa, xx⟩ := m.live i hi U hu x xi
    refine ⟨a, ha, b, hb, o.2.1 a ha x px b hb ax xb, fun z hz az zb =>
      (mem x hx z hz).mpr ⟨i, hi, xi, U, hu, ?_⟩⟩
    have xz := betweenCut o (m.sub ord hi hu) ha hb hz az zb xa xx
    exact ⟨⟨a, ha, b, hb, az, zb, xz.symm.trans xa, xz.symm.trans xx⟩, xz⟩
  intro x hx y hy z hz xg yg
  obtain_dep ⟨i, hi, xi⟩ := marks x hx
  obtain_dep ⟨j, hj, yj⟩ := marks y hy
  have xz := (mem x hx z hz).mp xg
  have yz := (mem y hy z hz).mp yg
  rcases ord.wellOrder.linear.compare i hi j hj with e | ij | ji
  · exact anti x hx y hy (gapOverlap C o ord m hi hj xi yj xz yz (Or.inl (C.1.eq_of_same_members i j e)))
  · exact anti x hx y hy (gapOverlap C o ord m hi hj xi yj xz yz (Or.inr ij))
  · exact (anti y hy x hx (gapOverlap C o ord m hj hi yj xi yz xz (Or.inr ji))).symm

include m o C in
theorem levelNonempty (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (cc : LineCCC I ω X L) (ns : ¬ SeparableOrder I ω X L) (hi : M.mem i κ) :
    ∃ x, Mark M F i x := by
  obtain ⟨U, hu⟩ := m.past i hi
  let ρ : Env M 1 := ⟨fun i => [F].get i, fun _ => F⟩
  let φ : BinarySchema 1 := {
    code := closedₛ mark_m (.bound 2) (.bound 1) .newest }
  have sat j x : φ.denote ρ j x ↔ Mark M F j x := readₛ mark_sat_l M C.1 ..
  have small : M.CardinalLessOrEqual I U ω := by
    refine ZFC.countable_cover_l I C hw φ ρ ((hk.2 i (hk.1.mem hi)).mp hi) ?_ ?_
    · intro j ji D hd
      have hj := hk.1.transitive i hi j ji
      have row x hx := (sat j x).mp ((hd x).mp hx).2
      refine gapSmall C o hk.1 m cc (fun x hx => ⟨j, hj, row x hx⟩) ?_
      intro x hx y hy xy
      obtain ⟨V, hv⟩ := m.past j hj
      exact m.uniqueAt hj hv (row x hx) (row y hy) (gapRead C o hk.1 m hj hv (row x hx) xy).2
    · exact fun x hx => ((hu x).mp hx).imp fun j h => ⟨h.1, (sat j x).mpr h.2⟩
  have sub := m.sub hk.1 hi hu
  apply Classical.byContradiction
  intro empty
  refine ns ⟨U, sub, small, fun a ha b hb ab => ?_⟩
  apply Classical.byContradiction
  intro gap
  obtain_dep ⟨x, hx, lx⟩ := liveOfGap o sub ha hb ab (fun z hz az zb => gap ⟨z, hz, az, zb⟩)
  obtain_dep ⟨y, yi, _⟩ := m.covers i hi U hu x hx lx
  exact empty ⟨y, yi⟩

end InfinitaryCombinatorics.Suslin
