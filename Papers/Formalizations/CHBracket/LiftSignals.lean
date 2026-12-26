import Formalizations.CHBracket.TailBoxes

/-!
# Ground names for the coordinates of the lifted address

At each bit take the join of representatives of just those finite
faces ending in a one. Disjointness is needed only after applying
the homomorphism.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

def unitFace (p : M.Star) (j : M.Later) {n : ℕ} (w : Word n) :=
  p.part {j} (fun _ => w)

def bitRow (p : M.Star) (j : M.Later) (k : ℕ) (i : Stage κ) : B κ :=
  ⨆ a : {a : Word (k+1) // a (Fin.last k) = true}, cone (M.sample (M.unitFace p j a.val) i)

theorem bit_value (p : M.Star) (j : M.Later) (k : ℕ) :
    M.H (M.bitRow p j k) =
      ⨆ a : {a : Word (k+1) // a (Fin.last k) = true}, cone (M.unitFace p j a.val) := by
  let W := {a : Word (k+1) // a (Fin.last k) = true}
  have h : #W < κ := (Cardinal.lt_aleph0_of_finite W).trans M.unc
  rw [show M.H (M.bitRow p j k) = _ from
    M.presentation.join h (fun a i => cone (M.sample (M.unitFace p j a.val) i))]
  exact iSup_congr fun _ => M.represented _

theorem bit_face (p : M.Star) (j : M.Later) (k : ℕ) (w : Word (k+1)) :
    cone (M.unitFace p j w) ≤ M.H (fun i => digit (M.bitRow p j k i) (w (Fin.last k))) := by
  cases e : w (Fin.last k) with
  | true =>
    simp only [digit,↓reduceIte]
    rw [M.bit_value]
    exact le_iSup_of_le ⟨w,e⟩ le_rfl
  | false =>
    change _ ≤ M.H (M.bitRow p j k)ᶜ
    rw [map_compl',M.bit_value]
    apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff,inf_iSup_eq]
    exact iSup_eq_bot.mpr fun a =>
      Family.separated (Finset.mem_singleton_self j) (fun h =>
        Bool.false_ne_true (e.symm.trans ((congrFun h (Fin.last k)).trans a.property)))

theorem bit_at {p q : M.Star} (l : q ≤ p) (j : M.Later) (k : ℕ) (d : Bool)
    (fixed : ∀ x y, liftAddr l x y j k = d) :
    cone q ≤ M.H (fun i => digit (M.bitRow p j k i) d) := by
  refine cone_le_of_dense fun t le => ?_
  obtain ⟨r,u,w,sub⟩ := tail_predense (le.trans l) {j} (k+1)
  have h : r ≤ M.unitFace p j (w j) := sub.trans (Family.part_congr (p := p)
    (S := {j}) (w := w) (v := fun _ => w j) (fun _ hi => by rw [Finset.mem_singleton.mp hi])).le
  have e := Family.fits_part sub default default j (Finset.mem_singleton_self j)
  rw [lift_comp (u.trans le) l] at e
  have eq : w j (Fin.last k) = d := (congrFun e.symm (Fin.last k)).trans (fixed _ _)
  rw [← eq]
  exact ⟨r,u,(cone_mono h).trans (M.bit_face _ _ _ _)⟩

def label (p : M.Star) (K : Coordinates M.Later) (i : Stage κ) : Signal (B κ) :=
  (fun k => M.bitRow p ⊥ k i,fun k => M.bitRow p (K.schedule k) (K.code k).2 i)

theorem local_label {p q : M.Star} (K : Coordinates M.Later) (l : q ≤ p) (a : Z) (n : ℕ)
    (test : ∀ x y, Close n a (K.view (liftAddr l x y))) :
    cone q ≤ M.H (fun i => nearZ (M.label p K i) a n) := by
  have first (k : Fin n) : ∀ᶠ i in M.U,
      cone (M.sample q i) ≤ digit ((M.label p K i).1 k.val) (a.1 k.val) :=
    (M.read _ _).mp (M.bit_at l _ _ _ (fun _ _ => ((test _ _).1 _ k.isLt).symm))
  have rest (k : Fin n) : ∀ᶠ i in M.U,
      cone (M.sample q i) ≤ digit ((M.label p K i).2 k.val) (a.2 k.val) :=
    (M.read _ _).mp (M.bit_at l _ _ _ (fun _ _ => ((test _ _).2 _ k.isLt).symm))
  apply (M.read _ _).mpr
  filter_upwards [M.all_countable first,M.all_countable rest] with i u v
  exact le_solid fun o e => ⟨fun k hk =>
    ((digit_iff _ o _ _).mp (o.mono e (u ⟨k,hk⟩))).symm,fun k hk =>
    ((digit_iff _ o _ _).mp (o.mono e (v ⟨k,hk⟩))).symm⟩

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
