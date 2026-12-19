import FineClosure

/-! # Directed unions of hulls

A family need only enforce each instruction eventually. This is the
continuity needed when the cut in the instruction order and the ordinal
seed increase simultaneously. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B s t i p q X Y D : M.Domain}

set_predicate Directed_d / directed_m (D) in M :=
  ⟪(∃ Y, Y ∈ D) ∧ ∀ Y ∈ D, ∀ W ∈ D, ∃ V ∈ D,
    Formula.satisfies_subset_iff(Y,V) ∧ Formula.satisfies_subset_iff(W,V)⟫

set_predicate Covered_d / covered_m (D p) in M :=
  ⟪∀ x ∈ p, ∃ Y ∈ D, x ∈ Y⟫

private set_predicate Compact_d / compact_m (D p) in M :=
  ⟪Covered_d(D,p) → ∃ Y ∈ D, Formula.satisfies_subset_iff(p,Y)⟫

theoremₛ Directed_d.compact (Z : M.Models ZF) (hw : M.IsOmega ω) (dir : Directed_d D)
    (fp : Finite_d (pairs Z) ω p) (cov : Covered_d D p) :
    ∃ Y, M.mem Y D ∧ M.MemberSubset p Y := by
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let φ : UnarySchema 1 := {code := closedₛ compact_m (.bound 1) .newest}
  have read p : φ.denote ρ p ↔ Compact_d D p := readₛ compact_sat_l ..
  apply (read p).mp (ZF.finite_ind_l (pairs Z) Z hw φ ρ ?_ ?_ p fp) cov
  · intro E he
    exact (read E).mpr fun _ => dir.1.imp fun _ h => ⟨h,fun x hx => (he x hx).elim⟩
  · intro A a W _ ih add
    apply (read W).mpr
    intro c
    obtain ⟨Y,yd,ay⟩ := (read A).mp ih fun x hx => c x ((add x).mpr (Or.inl hx))
    obtain ⟨V,vd,av⟩ := c a ((add a).mpr (Or.inr rfl))
    obtain ⟨T,td,yt,vt⟩ := dir.2 Y yd V vd
    exact ⟨T,td,fun x hx => ((add x).mp hx).elim (fun h => yt x (ay x h))
      (fun e => e.symm ▸ vt a av)⟩

def Enforced (D s : M.Domain) : Prop :=
  ∀ e, M.mem e s → ∀ Y, M.mem Y D → ∃ W, M.mem W D ∧ M.MemberSubset Y W ∧
    ∀ a b, Rule_d e a b → M.MemberSubset a W → M.MemberSubset b W

theoremₛ enforced_of_all (cl : ∀ Y, M.mem Y D → Shut_d s Y) : Enforced D s :=
  fun e he Y hy => ⟨Y,hy,fun _ => id,cl Y hy e he⟩

theoremₛ directed_shut (Z : M.Models ZF) (hw : M.IsOmega ω) (dir : Directed_d D)
    (u : ∀ x, M.mem x X ↔ ∃ Y, M.mem Y D ∧ M.mem x Y)
    (data : Stock_d (pairs Z) ω U s) (en : Enforced D s) : Shut_d s X := by
  intro e he a b r sub x hx
  obtain ⟨Y,yd,ay⟩ := dir.compact Z hw (data.read he r).2.2.1
    (fun y h => (u y).mp (sub y h))
  obtain ⟨W,wd,yw,c⟩ := en e he Y yd
  exact (u x).mpr ⟨W,wd,c a b r (fun y h => yw y (ay y h)) x hx⟩

theoremₛ Hull_d.covered (Z : M.Models ZF) (hw : M.IsOmega ω)
    (base : Stock_d (pairs Z) ω U B) (top : Stock_d (pairs Z) ω U s)
    (h : Hull_d U B s i p q X) (dir : Directed_d D)
    (hi : Covered_d D i) (hp : Covered_d D p) (hq : Covered_d D q)
    (fixed : ∀ Y, M.mem Y D → Shut_d B Y) (step : Enforced D s) :
    Covered_d D X := by
  obtainₛ A, u := ⟪⋃D⟫
  have sub {t} (c : Covered_d D t) : M.MemberSubset t A :=
    fun x hx => (u x).mpr (c x hx)
  have xa := h.2.2 A ⟨sub hi,sub hp,sub hq,directed_shut Z hw dir u base
    (enforced_of_all fixed),directed_shut Z hw dir u top step⟩
  exact fun x hx => (u x).mp (xa x hx)

theoremₛ Hull_d.capture (Z : M.Models ZF) (hw : M.IsOmega ω)
    (base : Stock_d (pairs Z) ω U B) (top : Stock_d (pairs Z) ω U s)
    (h : Hull_d U B s i p q X) (dir : Directed_d D)
    (hi : Covered_d D i) (hp : Covered_d D p) (hq : Covered_d D q)
    (fixed : ∀ Y, M.mem Y D → Shut_d B Y) (step : Enforced D s)
    (fin : Finite_d (pairs Z) ω t) (sub : M.MemberSubset t X) :
    ∃ Y, M.mem Y D ∧ M.MemberSubset t Y :=
  dir.compact Z hw fin fun x hx => h.covered Z hw base top dir hi hp hq fixed step x (sub x hx)

end InfinitaryCombinatorics.Jensen.Fine
