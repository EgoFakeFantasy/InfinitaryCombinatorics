import GapTree

/-! Realize the gap order, its levels and its ccc in the ground model. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})
set_predicate IsMark[M] / isMark_m (κ F x) in M :=
  ⟪∃ i ∈ κ, Mark(F, i, x)⟫
end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}
include C

theorem gapTree (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (o : DenseOrder M X L) (cc : LineCCC I ω X L) (ns : ¬ SeparableOrder I ω X L)
    (m : Marking M X L F κ) :
    ∃ P R H, Tree_d M κ P R H ∧ Ccc_d M I ω P R P ∧
      (∀ x y, Entry_d M x y R → InGap M κ X L F y x) ∧
      ∀ x i, Entry_d M x i H → Mark M F i x := by
  let ρ : Env M 2 := ⟨fun i => [κ,F].get i, fun _ => κ⟩
  let φ : UnarySchema 2 := {
    code := closedₛ isMark_m (.bound 1) (.bound 2) .newest }
  obtain ⟨P, h⟩ := ZF.separation_exists_d Z φ ρ X
  have mem x : M.mem x P ↔ IsMark M κ F x := by
    have eq : M.mem x P ↔ M.mem x X ∧ IsMark M κ F x :=
      (h x).trans (and_congr_right fun _ => readₛ isMark_sat_l M C.1 ..)
    exact eq.trans ⟨And.right, fun p => by
      obtain_dep ⟨i, hi, xi⟩ := p
      exact ⟨m.point hi xi, i, hi, xi⟩⟩
  let σ : Env M 4 := ⟨fun i => [κ,X,L,F].get i, fun _ => κ⟩
  let ψ : BinarySchema 4 := {
    code := closedₛ inGap_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1) }
  obtain_dep ⟨R, _, rel⟩ := ZF.exists_setRelationOn_of_denote Z I ψ σ P
  have edge x y : Entry_d M x y R ↔ M.mem x P ∧ M.mem y P ∧ InGap M κ X L F y x :=
    (rel x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ inGap_sat_l M C.1 ..)
  have gap x y hxy := ((edge x y).mp hxy).2.2
  let τ : Env M 2 := ⟨fun i => [κ,F].get i, fun _ => κ⟩
  let χ : BinarySchema 2 := {
    code := closedₛ markHeight_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat x i : χ.denote τ x i ↔ MarkHeight M κ F x i := readₛ markHeight_sat_l M C.1 ..
  obtain_dep ⟨H, fn, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I χ τ
    (source := P) (target := κ)
    (fun x hx => ((mem x).mp hx).imp fun i hi => (sat x i).mpr hi)
    (fun x _ i j hi hj => m.unique C o hk.1 ((sat x i).mp hi).1 ((sat x j).mp hj).1
      ((sat x i).mp hi).2 ((sat x j).mp hj).2)
    (fun x i _ hi => ((sat x i).mp hi).1)
  have level x i : Entry_d M x i H ↔ M.mem x P ∧ MarkHeight M κ F x i :=
    (spec x i).trans (and_congr_right fun _ => sat x i)
  have mark x i e := ((level x i).mp e).2.2
  have tr x y z (hx : M.mem x P) (hy : M.mem y P) (hz : M.mem z P)
      (xy : Entry_d M x y R) (yz : Entry_d M y z R) : Entry_d M x z R := by
    obtain_dep ⟨j, hj, yj, V, hv, lx, yx⟩ := gap x y xy
    obtain_dep ⟨i, hi, zi, U, hu, _, zy⟩ := gap y z yz
    rcases gapLater C o hk.1 m hi hj zi yj (gap y z yz) with ij | ⟨rfl, _⟩
    · have sub := hu.mono hv (hk.1.mem hj) ij
      exact (edge x z).mpr ⟨hx, hz, i, hi, zi, U, hu, lx.restrict sub, zy.trans (yx.restrict sub)⟩
    · exact xy
  have order : Cond_order_d M P R P := {
    refl := by
      intro x hx
      obtain_dep ⟨i, hi, xi⟩ := (mem x).mp hx
      obtain ⟨U, hu⟩ := m.past i hi
      exact (edge x x).mpr ⟨hx, hx, i, hi, xi, U, hu, (m.live i hi U hu x xi).2, fun _ _ => Iff.rfl⟩
    trans := tr
    zero := fun x _ e => False.elim (KP.mem_irrefl_d K P ((edge x P).mp e).2.1) }
  refine ⟨P, R, H, ⟨order, ?_, ?_, fn.2.2, ?_, ?_⟩, ?_, gap, mark⟩
  · rintro x y hx hy ⟨t, tx, ty⟩
    obtain_dep ⟨i, hi, xi⟩ := (mem x).mp hx
    obtain_dep ⟨j, hj, yj⟩ := (mem y).mp hy
    have xy := gapOverlap C o hk.1 m hi hj xi yj (gap t x tx.2.2) (gap t y ty)
    rcases hk.1.wellOrder.linear.compare i hi j hj with e | ij | ji
    · exact Or.inr ((edge y x).mpr ⟨hy, hx, xy (Or.inl (C.1.eq_of_same_members i j e))⟩)
    · exact Or.inr ((edge y x).mpr ⟨hy, hx, xy (Or.inr ij)⟩)
    · exact Or.inl ((edge x y).mpr ⟨hx, hy, gapOverlap C o hk.1 m hj hi yj xi
        (gap t y ty) (gap t x tx.2.2) (Or.inr ji)⟩)
  · intro i hi
    obtain ⟨x, xi⟩ := levelNonempty C o m hw hk cc ns hi
    have hx := (mem x).mpr ⟨i, hi, xi⟩
    exact ⟨x, hx, (level x i).mpr ⟨hx, hi, xi⟩⟩
  · intro j hj i ij x hx xj
    have hi := hk.1.transitive j hj i ij
    obtain ⟨U, hu⟩ := m.past i hi
    obtain ⟨V, hv⟩ := m.past j hj
    obtain ⟨px, live⟩ := m.live j hj V hv x (mark x j xj)
    have lx := live.restrict (hu.mono hv (hk.1.mem hj) ij)
    obtain_dep ⟨y, yi, xy, _⟩ := m.covers i hi U hu x px lx
    have hy := (mem y).mpr ⟨i, hi, yi⟩
    exact ⟨y, hy, (edge x y).mpr ⟨hx, hy, i, hi, yi, U, hu, lx, xy.symm⟩,
      (level y i).mpr ⟨hy, hi, yi⟩⟩
  · exact fun x _ y _ i hi j hj xy xi yj =>
      gapLater C o hk.1 m hj hi (mark y j yj) (mark x i xi) (gap x y xy)
  intro A anti
  refine gapSmall C o hk.1 m cc (fun x hx => (mem x).mp (anti.1 x hx).1) ?_
  intro x hx y hy xy
  have px := (anti.1 x hx).1
  have py := (anti.1 y hy).1
  exact anti.2 x y hx hy ⟨y, ⟨py, ne_of_mem C py, (edge y x).mpr ⟨py, px, xy⟩⟩, order.refl y py⟩

end InfinitaryCombinatorics.Suslin
