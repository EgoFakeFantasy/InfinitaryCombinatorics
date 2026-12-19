import MorassTailOrder

/-! # Realizing a small interval of path ranks in one old row

Bound the delays in seeing the relevant prefixes by regularity. A
single later row then represents the interval in its correct order.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Late_d / late_m (D F q a j) in M :=
  ⟪¬ ∃ r, rd_entry0_sat_l(r,a,F) ∧ Visibility_d(D,q,j,r)⟫

theoremₛ Line.visible (ctx : Line Z D κ P) (base : Base Z ω κ)
    (t : TailRank_d D P p F) (all : ∀ x, M.mem x κ → ∃ r, Rd_entry_d r x F)
    (qu : Rd_entry_d q u F) (uk : M.mem u κ) :
    ∃ j, M.mem j κ ∧ ∀ a, M.mem a u → ∃ r, Rd_entry_d r a F ∧ Visibility_d D q j r := by
  let ρ : Env M 3 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push F |>.push q
  let φ : BinarySchema 3 := {code := closedₛ late_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read a j : φ.denote ρ a j ↔ Late_d D F q a j :=
    readₛ late_sat_l Z.1 ..
  have hq := ctx.path (t.mem qu).1
  obtain ⟨j,jk,v⟩ := base.outside φ ρ (few_mem Z uk) (by
    intro a au
    obtain ⟨r,ra⟩ := all _ (ctx.down uk au)
    have hr := ctx.path (t.mem ra).1
    obtain ⟨i,_,_,s⟩ := (t.order ra qu).mpr au
    refine ⟨i,hr.idx s.1,?_⟩
    intro j jk ij m
    obtain ⟨x,jx⟩ := hr.get jk
    exact (read _ _).mp m ⟨r,ra,x,s.shadow.later ctx.toStage hr hq ij jx⟩)
  exact ⟨j,jk,fun a au => Classical.byContradiction fun h => v a au ((read _ _).mpr h)⟩

structure Window (Z : M.Models ZF) (D κ P p F q u j z b : M.Domain) : Prop
    extends Line Z D κ P where
  mp : M.mem p P
  rank : TailRank_d D P p F
  last : Rd_entry_d q u F
  start : Shadow_d D p q j z
  finish : Rd_entry_d j b q
  all : ∀ a, M.mem a u → ∃ r, Rd_entry_d r a F ∧ Visibility_d D q j r

theoremₛ Line.window (ctx : Line Z D κ P)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : NarrowLevels_d D κ κ) (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ)
    (mp : M.mem p P) (ik : M.mem i κ) (uk : M.mem u κ) :
    ∃ F q j z b, M.mem i j ∧ Window Z D κ P p F q u j z b := by
  obtain ⟨F,t,e⟩ := ctx.tail base ht width big mp
  obtain ⟨q,qu⟩ := e u uk
  obtain ⟨l,lk,vis⟩ := ctx.visible base t e qu uk
  have hp := ctx.path mp
  have hq := ctx.path (t.mem qu).1
  obtain ⟨n,_,_,s⟩ := (t.mem qu).2
  obtain ⟨k,kk,nk,lk'⟩ := ctx.above (hp.idx s.1) lk
  obtain ⟨j,jk,ij,kj⟩ := ctx.above ik kk
  obtain ⟨z,jz⟩ := hp.get jk
  obtain ⟨b,jb⟩ := hq.get jk
  refine ⟨F,q,j,z,b,ij,ctx,mp,t,qu,
    s.shadow.later ctx.toStage hp hq (ctx.earlier jk kj nk) jz,jb,?_⟩
  intro a au
  obtain ⟨r,ra,_,d⟩ := vis _ au
  have hr := ctx.path (t.mem ra).1
  obtain ⟨y,jy⟩ := hr.get jk
  exact ⟨r,ra,y,d.later ctx.toStage hr hq (ctx.earlier jk kj lk') jy⟩

end InfinitaryCombinatorics.Jensen.Morass
