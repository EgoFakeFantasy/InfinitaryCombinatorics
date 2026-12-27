import Formalizations.CHBracket.Requests

/-!
# The failed-continuation table is in the original collection

A requested continuation in the first lift exists exactly when
almost every projected ground request has a solution. In the reverse
direction we lift the selected solutions from the designated collection.
Weak amenability is then applied to the whole table of successes.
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

variable {M}

def Offers (q : M.Star) (g : Guard M.Later) (v : M.C) (a : P κ) : Prop :=
  ∃ t : M.Star, t.base = a ∧ Family.Pure g q t ∧ cone t ≤ v

theorem Offers.down {q : M.Star} {g : Guard M.Later} {v : M.C} {a d : P κ}
    (l : d ≤ a) (h : Offers q g v a) : Offers q g v d := by
  obtain ⟨t,e,k,w⟩ := h
  have le := l.trans_eq e.symm
  exact ⟨t.rebase le,rfl,k.trans (.rebase le),(cone_mono (rebase_le le)).trans w⟩


variable [M.Prepared] [M.Levels] [M.Basic] [M.Requests]
  (q : M.Star) (g : Guard M.Later)

theorem offers_iff {v : Stage κ → B κ} (good : M.Good v) (a : P κ) :
    Offers q g (M.H v) a ↔ ∀ᶠ j in M.U, solvable (M.requestAt q g j a (v j)) := by
  constructor
  · rintro ⟨t,rfl,pure,le⟩
    filter_upwards [M.sample_base t,(M.sample_pure g q t).mp pure,(M.read t good).mp le]
      with j e h u
    exact ⟨_,e,h,u⟩
  intro h
  have req : M.Good (fun j => M.requestAt q g j a (v j)) :=
    (M.request_grid q g (M.fixed a) good.secondCol).row ⊥
  obtain ⟨t,et⟩ := M.every _ (Requests.sol req)
  have valid : ∀ᶠ j in M.U, Solves (M.requestAt q g j a (v j)) (M.sample t j) := by
    filter_upwards [h,et] with j m e
    rw [e]
    exact solves _ m
  obtain ⟨j,w,c⟩ := (valid.and (M.sample_base t)).exists
  exact ⟨t,c.symm.trans w.1,(M.sample_pure _ _ _).mpr (valid.mono fun _ z => z.2.1),
    M.write (valid.mono fun _ z => z.2.2)⟩

theorem local_offers {v : Stage κ → Stage κ → B κ} (good : M.Grid v) :
    M.Local (fun i => Offers q g (M.H (v i))) := by
  intro f a u w
  have eq : (fun i => Offers q g (M.H (v (f i))) (a i)) =
      fun i => ∀ᶠ j in M.U, solvable (M.requestAt q g j (a i) (v (f i) j)) :=
    funext fun i => propext (offers_iff q g (good.row _) _)
  rw [eq]
  exact (Requests.test.grid (M.request_grid q g w (good.diagonal u))).limit

theorem good_offers [M.Logic] {v : Stage κ → Stage κ → B κ} (good : M.Grid v) :
    M.Good (fun i => certified (Offers q g (M.H (v i)))) :=
  Local.certified (D := fun i => Offers q g (M.H (v i))) (local_offers q g good)

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
