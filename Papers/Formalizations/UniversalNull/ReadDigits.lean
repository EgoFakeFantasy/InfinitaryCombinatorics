import Formalizations.UniversalNull.ReadWindows

/-! Extend a local choice of digits arbitrarily outside the zone.
The associated null test has the prescribed value on the whole zone. -/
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

variable {Ω : Type u} [LinearOrder Ω]
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {B C : Completion (Joint s Ω)}

variable {x y : ℕ → Completion (Joint s Ω)} {a b : ℕ → p.Q}

variable {μ : Measure Bits} {H : NullHull μ (Completion (Joint s Ω))} {L : NullHull μ p.Q}

theorem Prep.read_biSup {ι : Type*} (P : ι → Prop)
    {y : ι → Completion (Joint s Ω)} {a : ι → p.Q}
    (d : ∀ i, P i → p.Read (y i) (a i)) :
    p.Read (⨆ i, ⨆ _ : P i, y i) (⨆ i, ⨆ _ : P i, a i) := by
  simpa only [iSup_subtype] using
    (Prep.read_iSup (fun i : Subtype P => d i.val i.property))

def Prep.ReadDigits (p : Prep s Ω) (d : Digits (Completion (Joint s Ω))) (r : Digits p.Q) :=
  ∀ j n, p.Read (d.val j n) (r.val j n)

variable {d : Digits (Completion (Joint s Ω))} {c : Digits p.Q}

theorem Prep.ReadDigits.up (e : p.ReadDigits d c) (h : q ≤ p) :
    q.ReadDigits d (c.up (Prep.up h).map) := fun j n => (e j n).up h

theorem Prep.ReadDigits.member (e : p.ReadDigits d c) (μ : Measure Bits)
    (f : ∀ i, p.Read (x i) (a i)) :
    p.Read (inNull μ d x) (inNull μ c a) :=
  Prep.read_iInf fun l => Prep.read_biSup (fun j => l ≤ j) fun j _ =>
    Prep.read_iSup fun n => (e j n).inf (Prep.read_inWindow f (chooseWindow μ j n))

theorem Prep.put_digits (p : Prep s Ω) (c : Digits p.Q) :
    ∃ d, p.ReadDigits d c := by
  let r (j n : ℕ) := p.cell (c.val j n) ⊔ if n = 0 then p.zoneᶜ else ⊥
  have t (j n) : p.Read (r j n) (c.val j n) := by
    unfold Read r
    rw [inf_sup_left,inf_eq_right.mpr (p.cell_zone _)]
    split <;> simp
  refine ⟨⟨r,?_,?_⟩,t⟩
  · intro j
    apply top_unique
    rw [← sup_compl_eq_top (x := p.zone)]
    apply sup_le
    · rw [← p.cell_top,← c.total j,p.cell_iSup]
      exact iSup_mono fun _ => le_sup_left
    exact le_iSup_of_le 0 (le_sup_of_le_right (by simp))
  intro j n m ne
  have z : p.zone ⊓ (r j n ⊓ r j m) = ⊥ := by
    have e := (t j n).inf (t j m)
    unfold Read at e
    rw [e,c.sep _ _ _ ne,p.cell_bot]
  have u (i) (hi : i ≠ 0) : r j i ≤ p.zone := by
    simp only [r,if_neg hi,sup_bot_eq]
    exact p.cell_zone _
  have l : r j n ⊓ r j m ≤ p.zone := by
    by_cases k : n = 0
    · exact inf_le_right.trans (u m (ne.symm.trans_eq k))
    exact inf_le_left.trans (u n k)
  exact (inf_eq_right.mpr l).symm.trans z


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
