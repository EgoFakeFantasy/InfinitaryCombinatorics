import Formalizations.UniversalNull.BitAgreement
import InfinitaryCombinatorics.Forcing.Refinement

/-! Extensional Boolean membership predicates on all real names.
The maximum principle below uses the library refinement of a cover.
Index sets for unions need not live in the same universe as the algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {a b : ℕ → Q} {v : Q} {μ : Measure Bits}

structure RealFamily (Q : Type u) [CompleteBooleanAlgebra Q] where
  val : (ℕ → Q) → Q
  change : ∀ x y, sameBits x y ⊓ val x ≤ val y

variable {ι : Type*}

def RealFamily.union (A : ι → RealFamily Q) : RealFamily Q where
  val x := ⨆ i, (A i).val x
  change x y := by
    rw [inf_iSup_eq]
    exact iSup_mono fun i => (A i).change x y

def RealFamily.ofHull (H : NullHull μ Q) : RealFamily Q where
  val := H.belongs
  change x y := by
    rw [H.belongs_agree (le_sameBits.mp (le_refl (sameBits x y)))]
    exact inf_le_right

def RealFamily.ofDigits (μ : Measure Bits) (d : Digits Q) : RealFamily Q where
  val := inNull μ d
  change x y := by
    rw [inNull_agree (le_sameBits.mp (le_refl (sameBits x y)))]
    exact inf_le_right

theorem RealFamily.agree (A : RealFamily Q) (h : ∀ i, v ⊓ a i = v ⊓ b i) :
    v ⊓ A.val a = v ⊓ A.val b := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · exact (inf_le_inf_right _ (le_sameBits.mpr h)).trans (A.change a b)
  exact (inf_le_inf_right _ (le_sameBits.mpr fun n => (h n).symm)).trans (A.change b a)

def RealFamily.diff (A B : RealFamily Q) : RealFamily Q where
  val x := A.val x ⊓ (B.val x)ᶜ
  change x y := by
    have h := le_sameBits.mp (le_refl (sameBits x y))
    exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (A.change x y))
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
        ((agree_compl (B.agree h)).le.trans inf_le_right))

theorem RealFamily.maximum (A : RealFamily Q) {v : Q} (l : v ≤ ⨆ x, A.val x) :
    ∃ x, v ≤ A.val x := by
  let b (x) := A.val x ⊔ vᶜ
  have t : (⨆ x, b x) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := v)]
    exact sup_le (l.trans (iSup_mono fun _ => le_sup_left))
      (le_iSup_of_le (fun _ => ⊥) le_sup_right)
  obtain ⟨w,e,u,k⟩ := refine_cover b t
  let y (n) := ⨆ x, w x ⊓ x n
  have s (x) : w x ≤ sameBits x y := by
    refine le_sameBits.mpr fun n => le_antisymm
      (le_inf inf_le_left (le_iSup (fun z => w z ⊓ z n) x)) ?_
    unfold y
    rw [inf_iSup_eq]
    refine iSup_le fun z => ?_
    by_cases r : x = z
    · subst z; exact inf_le_right
    rw [← inf_assoc,k x z r,bot_inf_eq]
    exact bot_le
  refine ⟨y,?_⟩
  rw [← inf_top_eq v,← u,inf_iSup_eq]
  refine iSup_le fun x => (le_inf (inf_le_right.trans (s x)) ?_).trans (A.change x y)
  apply (inf_le_inf_left _ (e x)).trans
  unfold b
  rw [inf_sup_left,inf_compl_eq_bot,sup_bot_eq]
  exact inf_le_right

def RealFamily.ofBound (b : WindowBound Q) (d : Digits Q) : RealFamily Q where
  val := b.limsup d
  change x y := by
    rw [b.limsup_agree (le_sameBits.mp (le_refl (sameBits x y)))]
    exact inf_le_right

variable {w : WindowBound Q}

def RealFamily.Evades (A : RealFamily Q) (w : WindowBound Q) (v : Q) :=
  ∀ d : Digits Q, v ≤ ⨆ a, A.val a ⊓ (w.limsup d a)ᶜ

theorem RealFamily.Evades.witness {A : RealFamily Q} (e : A.Evades w v) (d : Digits Q) :
    ∃ a, v ≤ A.val a ∧ v ⊓ w.limsup d a = ⊥ := by
  obtain ⟨a,h⟩ := (A.diff (RealFamily.ofBound w d)).maximum (e d)
  exact ⟨a,h.trans inf_le_left,disjoint_iff.mp
    (le_compl_iff_disjoint_right.mp (h.trans inf_le_right))⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
