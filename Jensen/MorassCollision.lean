import MorassForkGap

/-! # Repeated coordinates above each path

If every later coordinate distinguished the upper paths already
visible over p, each such slice would inject into its row. Together
with the initial segment these κ slices would cover the whole line.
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

set_predicate Over_d / overPath_m (D p i j q) in M :=
  ⟪i ∈ j ∧ Visibility_d(D,q,j,p)⟫

theoremₛ Line.collision (ctx : Line Z D κ P) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (width : NarrowLevels_d D κ κ)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ) (mp : M.mem p P) (ik : M.mem i κ) :
    ∃ j q r y, M.mem q P ∧ M.mem r P ∧ q ≠ r ∧ Over_d D p i j q ∧ Over_d D p i j r ∧
      Rd_entry_d j y q ∧ Rd_entry_d j y r := by
  apply Classical.byContradiction
  intro no
  let I := pairs Z
  obtain ⟨kθ,b⟩ := base.next ht
  obtainₛ U, upper := ⟪q ∈ P | UnderPath_d(D,p,q)⟫
  obtainₛ L, lower := ⟪q ∈ P | UnderPath_d(D,q,p)⟫
  have low := ctx.segment b kθ (fun j jk u C c =>
    b.ord.transitive _ kθ _ (width j jk u C c)) mp (A := L) (fun q m => (lower _).mp m)
  have un : M.IsUnionOfTwo P U L := by
    intro q
    constructor
    · intro mq
      rcases ctx.cmp mp mq with e|s|s
      · exact .inl ((upper _).mpr ⟨mq,.inl e⟩)
      · exact .inl ((upper _).mpr ⟨mq,.inr s⟩)
      exact .inr ((lower _).mpr ⟨mq,.inr s⟩)
    exact fun a => a.elim (fun m => ((upper q).mp m).1) (fun m => ((lower q).mp m).1)
  let ρ : Env M 3 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push p |>.push i
  let φ : BinarySchema 3 := {code := closedₛ overPath_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read j q : φ.denote ρ j q ↔ Over_d D p i j q :=
    readₛ overPath_sat_l Z.1 ..
  have small : Few_d I θ U := by
    apply b.cover φ ρ (few_mem Z kθ)
    · intro j jk X cut
      obtain ⟨u,C,c⟩ := ctx.cell jk
      have mem {q} (m : M.mem q X) : M.mem q P ∧ Over_d D p i j q :=
        ⟨((upper q).mp ((cut q).mp m).1).1,(read j q).mp ((cut q).mp m).2⟩
      obtainₛ F, fn, entry := ⟪q ∈ X ↦ y ∈ u | rd_entry0_sat_l(j,y,q)⟫ using I
      case total => exact fun _ m => (ctx.path (mem m).1).get jk
      case unique => exact fun _ m _ _ a e => (ctx.path (mem m).1).eq a e
      case bound => exact fun _ _ m e => ctx.point jk c ((ctx.path (mem m).1).point e)
      refine ⟨u,b.ord.transitive _ kθ _ (width _ jk _ _ c),F,fn,?_⟩
      intro q r y a e
      obtain ⟨mq,jy⟩ := (entry q y).mp a
      obtain ⟨mr,jy'⟩ := (entry r y).mp e
      exact Classical.byContradiction fun ne => no ⟨j,q,r,y,(mem mq).1,(mem mr).1,
        ne,(mem mq).2,(mem mr).2,jy,jy'⟩
    intro q mq
    obtain ⟨m,s⟩ := (upper q).mp mq
    obtain ⟨k,kk',e⟩ := s.eventual ctx.toLimit (ctx.path mp) (ctx.path m)
    obtain ⟨j,jk,ij,kj⟩ := ctx.above ik kk'
    obtain ⟨x,jx⟩ := (ctx.path mp).get jk
    exact ⟨j,jk,(read j q).mpr ⟨ij,x,e _ _ kj jx⟩⟩
  obtain ⟨δ,dθ,r⟩ := b.union small low un
  exact big (smaller Z r ((ht.2 _ (b.ord.mem dθ)).mp dθ))

end InfinitaryCombinatorics.Jensen.Morass
