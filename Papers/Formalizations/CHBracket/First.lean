import Formalizations.CHBracket.UltraEvents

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

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ)

theorem representatives {Q : Type} (p : Germ M.U Q) : ∃ f : Stage κ → Q, (f : Germ M.U Q) = p :=
  Germ.inductionOn p fun f => ⟨f,rfl⟩

def germ (Q : Type) [Preorder Q] : Presentation M (Germ M.U Q) Q where
  row p := (M.representatives p).choose
  order := by
    intro p q
    let witness (u : Germ M.U Q) : ∃ f : Stage κ → Q, (f : Germ M.U Q) = u :=
      Germ.inductionOn u fun f => ⟨f,rfl⟩
    exact (show p ≤ q ↔ ((witness p).choose : Germ M.U Q) ≤ (witness q).choose from by
      rw [(witness p).choose_spec,(witness q).choose_spec]).trans Germ.coe_le
  onto f := ⟨(f : Germ M.U Q),Germ.coe_eq.mp (M.representatives (f : Germ M.U Q)).choose_spec⟩

theorem germ_row {Q : Type} [Preorder Q] (p : Germ M.U Q) :
    ((M.germ Q).row p : Germ M.U Q) = p := (M.representatives p).choose_spec

variable [OrderBot (Stage κ)]

def presentation : Presentation M M.Star (P κ) := ⟨M.sample,M.order,M.every⟩
abbrev H := M.presentation.lift
abbrev C := Completion M.Star

def includeBase : CompleteLatticeHom (B κ) M.C :=
  (Family.projection (@Chip (Stage κ) _) M.Pay ⊤).embed

theorem base_iff {r : M.Star} {b : B κ} :
    cone r ≤ M.includeBase b ↔ cone r.base ≤ b :=
  (Family.projection (@Chip (Stage κ) _) M.Pay ⊤).cone_embed

theorem read (r : M.Star) (v : Stage κ → B κ) :
    cone r ≤ M.H v ↔ ∀ᶠ i in M.U, cone (M.sample r i) ≤ v i :=
  M.presentation.read r v

theorem represented (r : M.Star) : M.H (fun i => cone (M.sample r i)) = cone r :=
  M.presentation.cone_of r

theorem constant_event (b : B κ) : M.H (fun _ => b) = M.includeBase b := by
  apply completion_ext
  intro r
  rw [M.read,M.base_iff]
  refine ⟨fun h => ?_,fun e => (M.over_base r).mono fun _ l => (cone_mono l).trans e⟩
  by_contra n
  obtain ⟨p,l,hp⟩ := below_compl n
  have lt : r.rebase l ≤ r := Family.rebase_le l
  obtain ⟨i,⟨v,w⟩,a⟩ := (((M.over_base (r.rebase l)).and (M.order.mp lt)).and h).exists
  exact cone_pos _ (bot_unique ((le_inf ((cone_mono w).trans a)
    ((cone_mono v).trans hp)).trans_eq inf_compl_eq_bot))

theorem full_iff (v : Stage κ → B κ) : M.H v = ⊤ ↔ ∀ᶠ i in M.U, v i = ⊤ := by
  refine ⟨fun e => ?_,fun h => top_unique (order_on_cones fun p _ => (M.read _ _).mpr
    (h.mono fun _ u => le_top.trans_eq u.symm))⟩
  have l := (M.read (M.plain ⊤) v).mp (le_top.trans_eq e.symm)
  refine (l.and (M.on_constants ⊤)).mono fun i h => top_unique (order_on_cones fun p _ => ?_)
  exact (cone_mono (le_top.trans_eq h.2.symm)).trans h.1

theorem reflects {v w : Stage κ → B κ} :
    M.H v ≤ M.H w ↔ ∀ᶠ i in M.U, v i ≤ w i := by
  refine ⟨fun h => ?_,M.presentation.respects⟩
  have k : M.H (vᶜ ⊔ w) = ⊤ := by
    rw [SupHomClass.map_sup,map_compl']
    exact top_unique (compl_sup_eq_top.ge.trans (sup_le_sup_left h _))
  refine ((M.full_iff _).mp k).mono fun i e => ?_
  have e' : (v i)ᶜ ⊔ w i = ⊤ := e
  calc v i = v i ⊓ ((v i)ᶜ ⊔ w i) := by rw [e',inf_top_eq]
       _ ≤ w i := by rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq]; exact inf_le_right

theorem reflects_at (r : M.Star) (v : Stage κ → B κ) (h : cone r ≤ M.H v) :
    cone r.base ≤ ⨆ i, v i := by
  apply M.base_iff.mp
  rw [← M.constant_event]
  exact h.trans (M.reflects.mpr (Eventually.of_forall fun i => le_iSup v i))

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
