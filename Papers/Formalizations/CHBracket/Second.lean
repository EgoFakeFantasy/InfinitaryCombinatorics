import Formalizations.CHBracket.UltraSystem
import Formalizations.CHBracket.Synchronized

/-!
# The two copies over a shared prefix

In the second ultrapower we keep the second tail and replace its
ground prefix by the representative of the first condition. This
commutes with every cut. At the first cut it is a projection.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

abbrev Steps := Family.system (@Chip (Stage κ) _) M.Pay
abbrev Squares := Sync.system (@Chip (Stage κ) _) M.Pay
abbrev Square (s : WithTop M.Later) := Sync (@Chip (Stage κ) _) M.Pay s
abbrev Upper := M.upper M.Steps (Family.exactCut _ _)

variable {s t : WithTop M.Later}

def replace (p : M.Square s) (i : Stage κ) : M.Step s :=
  if h : M.sample p.left i ≤ p.right.base then p.right.rebase h else p.right

def mark (p : M.Square s) : Germ M.U (M.Step s) := Germ.ofFun (M.replace p)

theorem below (p : M.Square s) : ∀ᶠ i in M.U, M.sample p.left i ≤ p.right.base :=
  (M.over_base p.left).mono fun _ e => e.trans_eq p.same

theorem replace_le (p : M.Square s) (i : Stage κ) : M.replace p i ≤ p.right := by
  unfold replace
  split
  · exact Family.rebase_le _
  exact le_rfl

theorem replace_base (p : M.Square s) :
    ∀ᶠ i in M.U, (M.replace p i).base = M.sample p.left i :=
  (M.below p).mono fun _ l => by rw [replace,dite_eq_left l]; rfl

theorem mark_mono : Monotone (M.mark (s := s)) := by
  intro p q le
  refine Germ.coe_le.mpr ?_
  change ∀ᶠ i in M.U, M.replace p i ≤ M.replace q i
  filter_upwards [M.below p,M.below q,M.order.mp (Sync.left_le le)] with i hp hq h
  rw [replace,replace,dite_eq_left hp,dite_eq_left hq]
  exact Family.rebase_mono (Sync.right_le le) hp hq h

theorem restrict_mark (l : t ≤ s) (p : M.Square s) :
    M.proj M.Steps l (M.mark p) = M.mark (p.cut t) := by
  refine Germ.coe_eq.mpr ?_
  change ∀ᶠ i in M.U, (M.replace p i).cut t = M.replace (p.cut t) i
  filter_upwards [M.below p,M.below (p.cut t)] with i u v
  rw [replace,replace,dite_eq_left u,dite_eq_left v]
  exact Family.cut_rebase u _

def marks : Marks M.Squares M.Upper where
  mark := M.mark
  mono := fun {_ _ _} h => M.mark_mono h
  commute := M.restrict_mark

def start (r : M.Star) : Germ M.U (M.Step ⊥) :=
  Germ.ofFun (fun i => Family.pair (M.sample r i) ⊤)

theorem initial_mark (p : M.Square ⊥) : M.mark p = M.start p.left := by
  refine Germ.coe_eq.mpr ?_
  change ∀ᶠ i in M.U, M.replace p i = Family.pair (M.sample p.left i) ⊤
  exact (M.replace_base p).mono fun i e =>
    (Family.initial _).trans (by rw [e])

theorem start_order {r t : M.Star} : M.start r ≤ M.start t ↔ r ≤ t := by
  rw [M.order]
  exact ⟨fun h => (Germ.coe_le.mp h).mono fun _ l => Family.base_mono l,
    fun h => Germ.coe_le.mpr (h.mono fun _ e => Family.initial_le.mpr e)⟩

theorem start_onto : Function.Surjective M.start := by
  intro p
  obtain ⟨f,rfl⟩ := M.representatives p
  obtain ⟨r,h⟩ := M.every (fun i => (f i).base)
  refine ⟨r,Germ.coe_eq.mpr ?_⟩
  change ∀ᶠ i in M.U, Family.pair (M.sample r i) ⊤ = f i
  exact h.mono fun i e => by rw [e]; exact (Family.initial (f i)).symm

theorem base_projection : IsProjection (M.marks.mark (i := ⊥)) := by
  change IsProjection (M.mark (s := ⊥))
  refine ⟨M.mark_mono,fun p => ?_,fun p q l => ?_⟩
  · obtain ⟨r,rfl⟩ := M.start_onto p
    exact ⟨Sync.initial r,(M.initial_mark _).le⟩
  obtain ⟨r,rfl⟩ := M.start_onto q
  rw [M.initial_mark,M.start_order] at l
  exact ⟨Sync.initial r,Sync.initial_le.mpr l,(M.initial_mark _).le⟩

def tower : M.marks.Tower := Classical.choice M.marks.coherent_tower

abbrev SquareB := Completion (M.Square ⊤)

def second : BoundedLatticeHom (Stage κ → M.C) M.SquareB :=
  (M.tower.π ⊤).comp (M.germ M.Star).lift

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
