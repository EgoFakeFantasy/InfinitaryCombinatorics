import Formalizations.CHBracket.SquareEdge
import Formalizations.CHBracket.OfferTable

/-!
# Adding a whole row of constraints

The double lift of the pair event is already true throughout the
synchronized square. Applying pure transfer to that same event on
all protected faces yields an extension preserving the guard. This
permits a single intersection for all later target ordinals.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable {M}

variable {p q : M.Star} {K : Coordinates M.Later} {b : Stage κ → Stage κ → B κ}

theorem Palette.offer [M.Prepared] [M.Basic] [M.Replacements] [M.Levels]
    [M.Signals] [M.EdgeMap] (pal : Palette p K (M.twice b)) (good : M.Grid b) (g : Guard M.Later)
    (l : q ≤ p) {r : M.Star} (u : r ≤ p) (le : r.base ≤ q.base) :
    cone r ≤ M.H (fun i => certified (Offers q g (M.H (Edges p K b i)))) := by
  let v := fun (_ : Assignment g.1 g.2) i => M.H (Edges p K b i)
  have h (a : Assignment g.1 g.2) :
      cone (⟨r,(q.rebase le).face g.1 a,rfl⟩ : M.Square ⊤) ≤ M.second (v a) :=
    pal.edges _ u (((q.rebase le).face_le _).trans ((rebase_le le).trans l))
  refine (M.pure_transfer (q.rebase le) v (fun _ => ⟨_,edges_grid p K good,rfl⟩) r rfl h).trans (M.respects
    (Eventually.of_forall fun i => ?_))
  refine iSup_le fun a => iSup_le fun w => certify (D := Offers q g _) ?_
  obtain ⟨t,e,k,s⟩ := w
  exact ⟨t,e,(Family.Pure.rebase le).trans k,(Family.face_cover t g.1 g.2).trans (iSup_le s)⟩

theorem refine_below {Q : Type} [Preorder Q] {r p : Q} (h : cone r ≤ cone p) :
    ∃ t ≤ r, t ≤ p := cone_compat.mp (by rw [inf_eq_left.mpr h]; exact cone_pos _)

def active [M.Prepared] (p : M.Star) (i : Stage κ) := cone (M.sample p i)

variable [M.Prepared] [M.Basic] [M.Replacements] [M.Levels] [M.Signals] [M.EdgeMap]
  [M.Logic] [M.Requests]

theorem Palette.add (pal : Palette p K (M.twice b)) (good : M.Grid b) (l : q ≤ p) (g : Guard M.Later) :
    ∀ᶠ i in M.U, active p i ⊓ cone q.base ≤
      certified (Offers q g (M.H (Edges p K b i))) := by
  let A := active p
  let D := fun _ : Stage κ => cone q.base
  refine (M.reflects (v := A ⊓ D) (w := fun i => certified (Offers q g (M.H (Edges p K b i))))
    (Basic.inf (Basic.cone (M.sample_good p)) (M.fixed _))
    (good_offers q g (edges_grid p K good))).mp ?_
  have e : M.H A = cone p := M.represented p
  rw [InfHomClass.map_inf,e,show M.H D = M.includeBase (cone q.base) from M.constant_event _]
  refine order_on_cones fun r h => cone_le_of_dense fun t k => ?_
  obtain ⟨z,lt,zp⟩ := refine_below ((cone_mono k).trans (h.trans inf_le_left))
  obtain ⟨d,dz,dq⟩ := refine_below (M.base_iff.mp
    ((cone_mono (lt.trans k)).trans (h.trans inf_le_right)))
  exact ⟨z.rebase dz,(rebase_le dz).trans lt,
    pal.offer good g l ((show z.rebase dz ≤ z from rebase_le dz).trans zp) dq⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
