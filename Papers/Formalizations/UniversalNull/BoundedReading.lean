import Formalizations.UniversalNull.ReadDigits
import Formalizations.UniversalNull.ReadHulls

/-! Read both an array of open approximations and its varying mass
constraints in the very same preparation condition. -/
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


variable {b₀ : WindowBound (Completion (Joint s Ω))} {b₁ : WindowBound p.Q}
    {V : BoundedHull (Completion (Joint s Ω))} {W₀ : BoundedHull p.Q}

def Prep.ReadBound (p : Prep s Ω) (b₀ : WindowBound (Completion (Joint s Ω)))
    (b₁ : WindowBound p.Q) :=
  ∀ j V, p.Read (b₀.allow j V) (b₁.allow j V)

theorem Prep.ReadBound.up (e : p.ReadBound b₀ b₁) (h : q ≤ p) :
    q.ReadBound b₀ (b₁.up (Prep.up h).map) :=
  fun j V => (e j V).up h

def Prep.ReadBounded (p : Prep s Ω) (V : BoundedHull (Completion (Joint s Ω)))
    (W₀ : BoundedHull p.Q) := p.ReadHull V.shell W₀.shell ∧ p.ReadBound V.bound W₀.bound

theorem Prep.ReadBounded.up (d : p.ReadBounded V W₀) (h : q ≤ p) :
    q.ReadBounded V (W₀.up (Prep.up h).map) :=
  ⟨d.1.up h,d.2.up h⟩

theorem Prep.read_bound (room : Room Ω) (b₀ : WindowBound (Completion (Joint s Ω)))
    (p : Prep s Ω) : ∃ q ≤ p, ∃ b₁, q.ReadBound b₀ b₁ := by
  letI := countable_windows
  obtain ⟨q,h,l,m⟩ := Prep.read_countable room
    (fun i : ℕ × Window => b₀.allow i.1 i.2) p
  exact ⟨q,h,⟨fun j W => l (j,W)⟩,fun j W => m (j,W)⟩

theorem Prep.read_bounded (room : Room Ω)
    (V : BoundedHull (Completion (Joint s Ω))) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ L, q.ReadBounded V L := by
  obtain ⟨q,h,b,u⟩ := Prep.read_bound room V.bound p
  obtain ⟨r,g,l,k⟩ := Prep.read_hull room V.shell q
  exact ⟨r,g.trans h,⟨l,b.up (Prep.up g).map,
    fun j n W => (k j n W).mono (u.up g j W) (V.fits j n W)⟩,k,u.up g⟩

theorem Prep.read_boundeds (room : Room Ω) (size : #I ≤ 𝔠)
    (V : I → BoundedHull (Completion (Joint s Ω))) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ L : I → BoundedHull q.Q, ∀ i, q.ReadBounded (V i) (L i) := by
  obtain ⟨q,k,e⟩ := Prep.meet size room (fun i => Prep.read_bounded room (V i)) p
  choose t u v w using e
  exact ⟨q,k,fun i => (v i).up (Prep.up (u i)).map,fun i => (w i).up (u i)⟩

theorem Prep.ReadDigits.bounded {d : Digits (Completion (Joint s Ω))} {c : Digits p.Q}
    (e : p.ReadDigits d c) (h : p.ReadBound b₀ b₁) (f : ∀ i, p.Read (x i) (a i)) :
    p.Read (b₀.limsup d x) (b₁.limsup c a) :=
  Prep.read_iInf fun l => Prep.read_biSup (fun j => l ≤ j) fun j _ =>
    Prep.read_iSup fun n => ((e j n).inf (h j (windowAt n))).inf (Prep.read_inWindow f _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
