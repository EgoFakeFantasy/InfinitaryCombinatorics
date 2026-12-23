import Formalizations.UniversalNull.NullThreads
import Formalizations.UniversalNull.HullCoding

/-! The truth values of the inequalities μ(W) ≤ 2^(-j-1) may
themselves be names. No regularity or origin of these names is
required in the preservation argument. The unweighted clopen
array reuses NullHull with the vacuous size bound. The actual
bound is enforced by the field `fits`. -/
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


structure WindowBound (M : Type u) where
  allow : ℕ → Window → M

def WindowBound.up (p : WindowBound M) (i : CompleteLatticeHom M N) : WindowBound N :=
  ⟨fun j W => i (p.allow j W)⟩

def WindowBound.hit (p : WindowBound M) (d : Digits M) (x : ℕ → M) (j : ℕ) :=
  ⨆ m, (d.val j m ⊓ p.allow j (windowAt m)) ⊓ inWindow x (windowAt m)

def WindowBound.limsup (p : WindowBound M) (d : Digits M) (x : ℕ → M) :=
  ⨅ l, ⨆ j ≥ l, p.hit d x j

theorem WindowBound.limsup_up (p : WindowBound M) (d : Digits M)
    (i : CompleteLatticeHom M N) (x : ℕ → M) :
    i (p.limsup d x) = (p.up i).limsup (d.up i) (i ∘ x) := by
  simp only [limsup,hit,up,Digits.up,_root_.map_iInf,_root_.map_iSup,
    InfHomClass.map_inf,inWindow_up]

structure BoundedHull (M : Type u) [CompleteBooleanAlgebra M] where
  shell : NullHull 0 M
  bound : WindowBound M
  fits : ∀ j n W, shell.val j n W ≤ bound.allow j W

def BoundedHull.up (p : BoundedHull M) (i : CompleteLatticeHom M N) : BoundedHull N :=
  ⟨p.shell.up i,p.bound.up i,fun j n W => OrderHomClass.mono i (p.fits j n W)⟩

theorem BoundedHull.ext {a b : BoundedHull M}
    (h : ∀ j n W, a.shell.val j n W = b.shell.val j n W)
    (k : ∀ j W, a.bound.allow j W = b.bound.allow j W) : a = b := by
  have e : a.bound = b.bound := by
    cases a with | mk _ A _ =>
      cases b with | mk _ B _ =>
        cases A; cases B
        exact congrArg WindowBound.mk (funext fun j => funext (k j))
  have t := NullHull.ext h
  cases a; cases b
  congr

def BoundedHull.cover (p : BoundedHull M) (i : CompleteLatticeHom M N)
    (d : Digits N) (j n : ℕ) : N :=
  ⨆ W : Window, ⨆ m : ℕ, ⨆ _ : W ≤ windowAt m,
    i (p.shell.val j n W) ⊓ (d.val j m ⊓ i (p.bound.allow j (windowAt m)))

theorem BoundedHull.term (p : BoundedHull M) (i : CompleteLatticeHom M N)
    (d : Digits N) (j n m : ℕ) (W : Window) (h : W ≤ windowAt m) :
    i (p.shell.val j n W) ⊓ (d.val j m ⊓ i (p.bound.allow j (windowAt m))) ≤
      p.cover i d j n :=
  le_iSup_of_le W (le_iSup₂_of_le m h le_rfl)

theorem BoundedHull.cover_up (p : BoundedHull M) (i : CompleteLatticeHom M N)
    (d : Digits N) {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (a : CompleteLatticeHom M A) (b : CompleteLatticeHom N B) (f : CompleteLatticeHom A B)
    (comm : ∀ t, b (i t) = f (a t)) (j n : ℕ) :
    b (p.cover i d j n) = (p.up a).cover f (d.up b) j n := by
  simp only [cover,up,WindowBound.up,NullHull.up,Digits.up,_root_.map_iSup,
    InfHomClass.map_inf,comm]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
