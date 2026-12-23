import Formalizations.UniversalNull.CaptureObstruction

/-! Mixing gives a single null test below the supremum of all
conditions on which some test covers the family. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

variable {v : M} {d d' : Digits M} {A : RealFamily M}

theorem Digits.mix {J : Type*} (w : J → M) (t : (⨆ i, w i) = ⊤)
    (s : ∀ i j, i ≠ j → w i ⊓ w j = ⊥) (d : J → Digits M) :
    ∃ g : Digits M, ∀ i j n, w i ⊓ g.val j n = w i ⊓ (d i).val j n := by
  let y (j n) := ⨆ i, w i ⊓ (d i).val j n
  have k (i j n) : w i ⊓ y j n = w i ⊓ (d i).val j n := by
    refine le_antisymm ?_ (le_inf inf_le_left (le_iSup (fun r => w r ⊓ (d r).val j n) i))
    unfold y
    rw [inf_iSup_eq]
    refine iSup_le fun l => ?_
    by_cases e : i = l
    · subst l; exact inf_le_right
    rw [← inf_assoc,s i l e,bot_inf_eq]
    exact bot_le
  refine ⟨⟨y,?_,?_⟩,k⟩
  · intro j
    apply top_unique
    refine t.ge.trans (iSup_le fun i => ?_)
    rw [← inf_top_eq (w i),← (d i).total j,inf_iSup_eq]
    exact iSup_mono fun n => (k i j n).ge.trans inf_le_right
  intro j m n e
  rw [← inf_top_eq (y j m ⊓ y j n),← t,inf_iSup_eq]
  apply bot_unique
  refine iSup_le fun i => ?_
  rw [inf_comm,← inf_assoc,k,inf_right_comm,k,inf_assoc,(d i).sep j n m e.symm,inf_bot_eq]

theorem WindowBound.mix (b : WindowBound M)
    (h : ∀ j n, v ⊓ d.val j n = v ⊓ d'.val j n) (y : ℕ → M) :
    v ⊓ b.limsup d y = v ⊓ b.limsup d' y := by
  simp only [limsup,hit,inf_iInf,inf_iSup_eq,← inf_assoc,h]

def RealFamily.outside (A : RealFamily M) (b : WindowBound M) (d : Digits M) :=
  ⨆ x, A.val x ⊓ (b.limsup d x)ᶜ

theorem RealFamily.test_or_escape (A : RealFamily M) (b : WindowBound M) (v : M)
    (h : ∀ t ≤ v, A.Evades b t → t = ⊥) :
    ∃ d : Digits M, ∀ x, v ⊓ A.val x ≤ b.limsup d x := by
  have m : v ⊓ (⨅ d, A.outside b d) = ⊥ :=
    h _ inf_le_left (fun d => inf_le_right.trans (iInf_le _ d))
  have c : v ≤ ⨆ d, (A.outside b d)ᶜ := by
    rw [← compl_iInf,le_compl_iff_disjoint_right,disjoint_iff]
    exact m
  let p (d : Digits M) := (A.outside b d)ᶜ ⊔ vᶜ
  have full : (⨆ d, p d) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := v)]
    exact sup_le (c.trans (iSup_mono fun _ => le_sup_left))
      (le_iSup_of_le (Digits.zero _) le_sup_right)
  obtain ⟨w,l,t,s⟩ := refine_cover p full
  obtain ⟨g,k⟩ := Digits.mix w t s id
  refine ⟨g,fun x => ?_⟩
  rw [← inf_top_eq (v ⊓ A.val x),← t,inf_iSup_eq]
  refine iSup_le fun d => ?_
  apply le_trans _ (inf_le_right (a := w d) (b := b.limsup g x))
  rw [b.mix (d' := d) (k d)]
  refine le_inf inf_le_right ?_
  have r : v ⊓ A.val x ⊓ w d ≤ (A.outside b d)ᶜ := by
    apply (inf_le_inf_left _ (l d)).trans
    unfold p
    rw [inf_sup_left,inf_right_comm v _ vᶜ,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]
    exact inf_le_right
  have u := r.trans (compl_le_compl (le_iSup (fun y => A.val y ⊓ (b.limsup d y)ᶜ) x))
  rw [compl_inf,compl_compl] at u
  have aa : v ⊓ A.val x ⊓ w d ≤ A.val x := inf_le_left.trans inf_le_right
  exact (le_inf aa u).trans (by rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq]; exact inf_le_right)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
