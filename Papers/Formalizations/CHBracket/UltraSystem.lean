import Formalizations.CHBracket.ExactRows
import Formalizations.CHBracket.Shape

/-!
# Exact systems on the represented rows

The carrier retains the actual rows and uses the eventual preorder.
This makes it possible to transfer equality of restrictions at every
index and inequalities almost everywhere.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

variable [M.Prepared] {s t : WithTop M.Later}

@[ext]
structure UStage (M : Hull κ) [OrderBot (Stage κ)] [M.Prepared] (s : WithTop M.Later) where
  row : Stage κ → M.Step s
  coded : M.Coded row

instance (s) : Preorder (M.UStage s) where
  le p q := ∀ᶠ i in M.U, p.row i ≤ q.row i
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ l k := (Eventually.and l k).mono fun _ e => e.1.trans e.2

theorem row_le {p q : M.UStage s} : p ≤ q ↔ ∀ᶠ i in M.U, p.row i ≤ q.row i := Iff.rfl

def upperTable : Presentation M (M.UStage ⊤) M.Star where
  row := UStage.row
  order := Iff.rfl

variable [M.Levels]

def proj (_ : s ≤ t) (p : M.UStage t) : M.UStage s :=
  ⟨_,p.coded.cut s⟩

theorem proj_mono (l : s ≤ t) : Monotone (M.proj l) :=
  fun _ _ e => (M.row_le.mp e).mono fun _ h => Family.cut_mono h s

theorem exact (l : s ≤ t) (p : M.UStage t) (q : M.UStage s)
    (h : q ≤ M.proj l p) : ∃ z ≤ p, M.proj l z = q := by
  obtain ⟨r,d,u,e⟩ := M.exact_rows l p.coded q.coded h
  exact ⟨⟨r,d⟩,u,UStage.ext (funext e)⟩

def Upper : System.{0} (WithTop M.Later) where
  P := M.UStage
  ord _ := inferInstance
  cut l := M.proj l
  proj := by
    intro i j l
    refine ⟨M.proj_mono l,fun q => ?_,fun p q h => ?_⟩
    · refine ⟨⟨_,q.coded.cut j⟩,M.row_le.mpr (Eventually.of_forall fun a => ?_)⟩
      exact (((q.row a).cut_cut l).trans (q.row a).cut_self).le
    obtain ⟨r,k,u⟩ := M.exact l p q h
    exact ⟨r,k,u.le⟩
  refl := fun p => UStage.ext (funext fun i => (p.row i).cut_self)
  comp := fun l _ p => UStage.ext (funext fun i => (p.row i).cut_cut l)

theorem upper_exact : M.Upper.Exact := M.exact

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
