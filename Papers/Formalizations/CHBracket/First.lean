import Formalizations.CHBracket.LocalEvents

/-!
# Lifting Boolean names through the first cut

The constant events are precisely the images of the prefix embedding.
In particular arbitrary ground Boolean parameters are allowed.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ)

variable [OrderBot (Stage κ)]

def includeBase : CompleteLatticeHom (B κ) M.C :=
  (Family.projection (@Chip (Stage κ) _) M.Pay ⊤).embed

theorem base_iff {r : M.Star} {b : B κ} :
    cone r ≤ M.includeBase b ↔ cone r.base ≤ b :=
  (Family.projection (@Chip (Stage κ) _) M.Pay ⊤).cone_embed

variable [M.Prepared] [M.Basic]

theorem constant_event (b : B κ) : M.H (fun _ => b) = M.includeBase b := by
  apply completion_ext
  intro r
  rw [M.read _ (M.fixed b),M.base_iff]
  refine ⟨fun h => ?_,fun e => (M.over_base r).mono fun _ l => (cone_mono l).trans e⟩
  by_contra n
  obtain ⟨p,l,hp⟩ := below_compl n
  have lt : r.rebase l ≤ r := Family.rebase_le l
  obtain ⟨i,⟨v,w⟩,a⟩ := (((M.over_base (r.rebase l)).and (M.order.mp lt)).and h).exists
  exact cone_pos _ (bot_unique ((le_inf ((cone_mono w).trans a)
    ((cone_mono v).trans hp)).trans_eq inf_compl_eq_bot))

theorem full_iff {v : Stage κ → B κ} (good : M.Good v) : M.H v = ⊤ ↔ ∀ᶠ i in M.U, v i = ⊤ := by
  refine ⟨fun e => ?_,fun h => top_unique (order_on_cones fun p _ => M.write
    (h.mono fun _ u => le_top.trans_eq u.symm))⟩
  have l := (M.read (M.plain ⊤) good).mp (le_top.trans_eq e.symm)
  refine (l.and (M.on_constants ⊤)).mono fun i h => top_unique (order_on_cones fun p _ => ?_)
  exact (cone_mono (le_top.trans_eq h.2.symm)).trans h.1

theorem reflects {v w : Stage κ → B κ} (a : M.Good v) (b : M.Good w) :
    M.H v ≤ M.H w ↔ ∀ᶠ i in M.U, v i ≤ w i := by
  refine ⟨fun h => ?_,M.presentation.respects⟩
  have k : M.H (vᶜ ⊔ w) = ⊤ := by
    rw [SupHomClass.map_sup,map_compl']
    exact top_unique (compl_sup_eq_top.ge.trans (sup_le_sup_left h _))
  refine ((M.full_iff (Basic.sup (Basic.compl a) b)).mp k).mono fun i e => ?_
  have e' : (v i)ᶜ ⊔ w i = ⊤ := e
  calc v i = v i ⊓ ((v i)ᶜ ⊔ w i) := by rw [e',inf_top_eq]
       _ ≤ w i := by rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq]; exact inf_le_right

theorem reflects_at (r : M.Star) (v : Stage κ → B κ) (h : cone r ≤ M.H v) :
    cone r.base ≤ ⨆ i, v i := by
  apply M.base_iff.mp
  rw [← M.constant_event]
  exact h.trans (M.respects (Eventually.of_forall fun i => le_iSup v i))

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
