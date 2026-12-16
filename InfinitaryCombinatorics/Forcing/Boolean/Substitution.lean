import InfinitaryCombinatorics.Forcing.Boolean.Formula

/-! Substitution of equal names under a condition. A quantified variable
is interpreted by the same name on both sides, including at limit ranks. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a b c d e : B}

private theorem imp_mono (h : b ⊓ c ≤ a) (k : b ⊓ d ≤ e) :
    b ⊓ (a ⇨ d) ≤ (c ⇨ e) := by
  apply le_himp_iff.mpr
  refine le_trans (le_inf (inf_le_left.trans inf_le_left) ?_) k
  exact (le_inf (inf_le_left.trans inf_le_right)
    ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h)).trans himp_inf_le

private theorem atom {x x' y y' : Name B}
    (hx : b ≤ Name.eqv x x') (hy : b ≤ Name.eqv y y') :
    b ⊓ Name.mem x y ≤ Name.mem x' y' := by
  refine (le_inf (inf_le_left.trans hy) ?_).trans (Name.mem_right _ _ _)
  exact (inf_le_inf_right _ (hx.trans_eq (Name.symm _ _))).trans (Name.mem_left _ _ _)

private theorem equal {x x' y y' : Name B}
    (hx : b ≤ Name.eqv x x') (hy : b ≤ Name.eqv y y') :
    b ⊓ Name.eqv x y ≤ Name.eqv x' y' := by
  refine (le_inf ?_ (inf_le_left.trans hy)).trans (Name.trans _ _ _)
  exact (inf_le_inf_right _ (hx.trans_eq (Name.symm _ _))).trans (Name.trans _ _ _)

theorem subst_le {n s : Nat} (p : Formula s n) {ρ σ : Assignment B n}
    (h : Agree b ρ σ) : b ⊓ value ρ p ≤ value σ p := by
  induction p with
  | falsum | truth => exact inf_le_right
  | mem x y => exact atom (h.term x) (h.term y)
  | atom sym _ args =>
    cases sym with
    | extensionalEq => exact equal (h.term _) (h.term _)
    | subset =>
      rw [value, value]
      refine le_iInf fun x => (inf_le_inf_left b (iInf_le _ x)).trans (imp_mono ?_ ?_)
      · exact (inf_le_inf_right _ (h.swap.term _)).trans (Name.mem_right _ _ _)
      · exact (inf_le_inf_right _ (h.term _)).trans (Name.mem_right _ _ _)
  | neg p ih =>
    rw [value, value, ← himp_bot, ← himp_bot]
    exact imp_mono (ih h.swap) inf_le_right
  | conj p q hp hq =>
    rw [value, value]
    exact le_inf ((inf_le_inf_left _ inf_le_left).trans (hp h))
      ((inf_le_inf_left _ inf_le_right).trans (hq h))
  | disj p q hp hq =>
    rw [value, value, inf_sup_left]
    exact sup_le_sup (hp h) (hq h)
  | imp p q hp hq => exact imp_mono (hp h.swap) (hq h)
  | iff p q hp hq =>
    rw [value, value]
    exact le_inf ((inf_le_inf_left _ inf_le_left).trans (imp_mono (hp h.swap) (hq h)))
      ((inf_le_inf_left _ inf_le_right).trans (imp_mono (hq h.swap) (hp h)))
  | forallE p ih =>
    rw [value, value]
    exact le_iInf fun x => (inf_le_inf_left b (iInf_le _ x)).trans (ih (h.push x))
  | existsE p ih =>
    rw [value, value, inf_iSup_eq]
    exact iSup_le fun x => le_iSup_of_le x (ih (h.push x))

theorem subst_value {n s : Nat} (p : Formula s n) {ρ σ : Assignment B n}
    (h : Agree b ρ σ) : b ⊓ value ρ p = b ⊓ value σ p :=
  le_antisymm (le_inf inf_le_left (subst_le p h)) (le_inf inf_le_left (subst_le p h.swap))

end InfinitaryCombinatorics.Forcing.Boolean
