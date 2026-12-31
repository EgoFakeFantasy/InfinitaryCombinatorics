import Formalizations.UniversalNull.ChargedIntervals
import Formalizations.UniversalNull.PreparationMeet

/-! Stabilization for coherent increasing assignments. The common
top after a play is charged, even if the charges chosen along the
play have no compatibility at all. -/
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

theorem Prep.stabilize_at (n : #I = 𝔠) (room : Room Ω) (f : ∀ p : Prep s Ω, p.Q)
    (mono : ∀ {p q} (h : q ≤ p), (Prep.up h).map (f p) ≤ f q) (p : Prep s Ω) :
    ∃ q ≤ p, ∀ r (h : r ≤ q), (Prep.up h).map (f q) = f r := by
  by_contra fail
  let U (_ : I) (a b : Prep s Ω) :=
    a ≤ p → ∀ h : b ≤ a, (Prep.up h).map (f a) < f b
  have enough (j : I) (a : Prep s Ω) : ∃ b ≤ a, U j a b := by
    by_cases e : a ≤ p
    · have u : ¬ ∀ r (h : r ≤ a), (Prep.up h).map (f a) = f r :=
        fun t => fail ⟨a,e,t⟩
      push Not at u
      obtain ⟨r,h,n⟩ := u
      exact ⟨r,h,fun _ _ => lt_of_le_of_ne (mono h) n⟩
    exact ⟨a,le_rfl,fun l => (e l).elim⟩
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT I
  obtain ⟨X,d,h,k⟩ := Prep.play n.le room enough p
  choose v a b t using k
  let w (i : WithTop I) := (Prep.up (d (le_top : i ≤ ⊤))).map (f (X i))
  apply (X ⊤).good.charged.no_intervals n (fun i => w i) (fun i => w (v i))
  · intro i
    have l := (Prep.up (d (le_top : v i ≤ ⊤))).strict_map (t i (h _) (d (a i).le))
    rw [Prep.up_apply] at l
    exact l
  intro i j ij
  have l := OrderHomClass.mono (Prep.up (d (le_top : (j : WithTop I) ≤ ⊤))).map
    (mono (d (b i j (WithTop.coe_lt_coe.mpr ij))))
  rw [Prep.up_apply] at l
  exact l

theorem Prep.stabilize (room : Room Ω) (f : ∀ p : Prep s Ω, p.Q)
    (mono : ∀ {p q} (h : q ≤ p), (Prep.up h).map (f p) ≤ f q) (p : Prep s Ω) :
    ∃ q ≤ p, ∀ r (h : r ≤ q), (Prep.up h).map (f q) = f r :=
  Prep.stabilize_at label_size room f mono p

theorem Prep.decides (n : #I ≤ 𝔠) (room : Room Ω) {α : I → Type*}
    (v : ∀ i, α i → Completion (Prep s Ω)) (cover : ∀ i, ⨆ a, v i a = ⊤)
    (p : Prep s Ω) :
    ∃ q ≤ p, ∃ a : ∀ i, α i, ∀ i, cone q ≤ v i (a i) := by
  have d (i) (b : Prep s Ω) : ∃ c ≤ b, ∃ a, cone c ≤ v i a :=
    cone_le_iSup_iff.mp (le_top.trans (cover i).ge) b le_rfl
  obtain ⟨q,h,w⟩ := Prep.meet n room d p
  choose b e a k using w
  exact ⟨q,h,a,fun i => (cone_mono (e i)).trans (k i)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
