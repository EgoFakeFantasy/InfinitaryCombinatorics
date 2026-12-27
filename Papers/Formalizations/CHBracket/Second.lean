import Formalizations.CHBracket.GridEvents
import Formalizations.CHBracket.RebaseTable

/-!
# The two copies over a shared prefix

The marks are jointly coded replacements of the ground prefix.
At the first cut the only data left are the ground prefixes.
Weak amenability and the first representation theorem give the
projection there.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

abbrev Steps := Family.system (@Chip (Stage κ) _) M.Pay
abbrev Squares := Sync.system (@Chip (Stage κ) _) M.Pay
abbrev Square (s : WithTop M.Later) := Sync (@Chip (Stage κ) _) M.Pay s
abbrev SquareB := Completion (M.Square ⊤)

class Replacements (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  update : M.Allows₃ (updateAt (Λ := Stage κ))

theorem replacements : ∀ᶠ N in fine M.inaccessible, N.Replacements (κ := κ) := by
  have p := M.iteration_size
  exact (fine_map₃ M.inaccessible p p p updateAt).mono fun _ h => ⟨h⟩

variable [M.Prepared] {s t : WithTop M.Later}

def replace (p : M.Square s) (i : Stage κ) : M.Step s :=
  if h : M.sample p.left i ≤ p.right.base then p.right.rebase h else p.right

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


variable [M.Replacements]

theorem replace_coded (p : M.Square s) : M.Coded (M.replace p) := by
  refine ⟨_,Replacements.update.grid (M.sample_good (p.right.cut ⊤)).secondCol
    (M.fixed p.right.base).firstCol (M.sample_good p.left).firstCol,fun i => ?_⟩
  by_cases h : M.sample p.left i ≤ p.right.base
  · rw [replace,dite_eq_left h,Family.cut_rebase]
    exact M.sample_update (r := p.right.cut ⊤) h
  rw [replace,dite_eq_right h]
  exact Eventually.of_forall fun _ => (no_update h).symm

def mark (p : M.Square s) : M.UStage s := ⟨_,M.replace_coded p⟩

theorem mark_mono : Monotone (M.mark (s := s)) := by
  intro p q le
  rw [M.row_le]
  change ∀ᶠ i in M.U, M.replace p i ≤ M.replace q i
  filter_upwards [M.below p,M.below q,M.order.mp (Sync.left_le le)] with i hp hq h
  rw [replace,replace,dite_eq_left hp,dite_eq_left hq]
  exact Family.rebase_mono (Sync.right_le le) hp hq h

variable [M.Levels]

theorem restrict_mark (l : t ≤ s) (p : M.Square s) :
    M.proj l (M.mark p) = M.mark (p.cut t) := by
  refine UStage.ext (funext fun i => ?_)
  change (M.replace p i).cut t = M.replace (p.cut t) i
  by_cases h : M.sample p.left i ≤ p.right.base
  · rw [replace,replace,dite_eq_left h,dite_eq_left (show
      M.sample (p.cut t).left i ≤ (p.cut t).right.base from h)]
    exact Family.cut_rebase h _
  rw [replace,replace,dite_eq_right h,dite_eq_right (show
    ¬ M.sample (p.cut t).left i ≤ (p.cut t).right.base from h)]
  rfl

def marks : Marks M.Squares M.Upper where
  mark := M.mark
  mono := fun {_ _ _} h => M.mark_mono h
  commute := M.restrict_mark

def start (r : M.Star) := M.mark (Sync.initial r)

omit [M.Levels] in
theorem initial_mark (p : M.Square ⊥) : M.mark p = M.start p.left := by
  have e : p = Sync.initial p.left := by
    refine Sync.ext rfl ?_
    exact p.right.initial.trans (by change _ = Family.pair p.left.base ⊤; rw [p.same])
  exact congrArg M.mark e

omit [M.Levels] in
theorem start_order {r t : M.Star} : M.start r ≤ M.start t ↔ r ≤ t := by
  rw [M.order,M.row_le]
  have a := M.replace_base (Sync.initial r)
  have b := M.replace_base (Sync.initial t)
  exact ⟨fun h => ((h.and a).and b).mono fun i e =>
    e.1.2.symm.le.trans ((Family.base_mono e.1.1).trans_eq e.2),
    fun h => ((h.and a).and b).mono fun i e =>
      Family.initial_le.mpr (e.1.2.le.trans (e.1.1.trans_eq e.2.symm))⟩

theorem start_dense (p : M.UStage ⊥) :
    ∃ r, M.start r ≤ p ∧ p ≤ M.start r := by
  obtain ⟨r,h⟩ := M.every _ p.coded.base
  have k := ((M.replace_base (Sync.initial r)).and h).mono fun _ e => e.1.trans e.2
  exact ⟨r,M.row_le.mpr (k.mono fun _ e => Family.initial_le.mpr e.le),
    M.row_le.mpr (k.mono fun _ e => Family.initial_le.mpr e.ge)⟩

theorem base_projection : IsProjection (M.marks.mark (i := ⊥)) := by
  change IsProjection (M.mark (s := ⊥))
  refine ⟨M.mark_mono,fun p => ?_,fun p q l => ?_⟩
  · obtain ⟨r,h,_⟩ := M.start_dense p
    exact ⟨Sync.initial r,h⟩
  obtain ⟨r,h,_⟩ := M.start_dense q
  exact ⟨Sync.initial r,Sync.initial_le.mpr
    (M.start_order.mp (h.trans (l.trans_eq (M.initial_mark p)))),h⟩

def tower : M.marks.Tower := Classical.choice M.marks.coherent_tower

def second : BoundedLatticeHom (Stage κ → M.C) M.SquareB :=
  (M.tower.π ⊤).comp M.upperTable.lift

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
