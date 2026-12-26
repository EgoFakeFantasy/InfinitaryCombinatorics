import InfinitaryCombinatorics.Constructible.DiamondClubs
import InfinitaryCombinatorics.Constructible.SquareRows
import DiamondStatement

/-! # Reading and writing the same guessing sequence

All points, not just nonzero limits, occur in the domain. The graph
clause specifies exactly the domain, codomain and row values. The
guessing tests are compared separately in both directions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {θ : Ordinal.{u}} {S D P : M.Domain} {d : θ.ToType → Set θ.ToType}

structure GuessGraph (d : θ.ToType → Set θ.ToType) (D P : M.Domain) : Prop where
  power : M.IsPowerSetOf P (E.val θ)
  fn : Fn0_d (E.val θ) P D
  read : ∀ i : θ.ToType, ∀ y, Rd_entry_d (E.point i) y D → E.row θ y = d i

def HasGraph (d : θ.ToType → Set θ.ToType) : Prop :=
  ∃ D P, E.GuessGraph d D P

theorem guess_rows (pow : M.IsPowerSetOf P (E.val θ)) (fn : Fn0_d (E.val θ) P D) :
    E.GuessGraph (E.rows θ D) D P := by
  refine ⟨pow,fn,?_⟩
  intro i A e
  ext y
  refine ⟨fun m => ⟨A,e,m⟩,?_⟩
  rintro ⟨B,f,h⟩
  exact Transitions.value_unique fn f e ▸ h

namespace GuessGraph
variable {E}

theorem sub (g : E.GuessGraph d D P) {i A} (r : Rd_entry_d i A D) :
    M.MemberSubset A (E.val θ) := (g.power _).mp (g.fn.bound_l r).2

theorem get (g : E.GuessGraph d D P) (i : θ.ToType) :
    ∃ A, Rd_entry_d (E.point i) A D := by
  obtain ⟨A,_,e⟩ := g.fn.2.1 _ (E.point_mem i)
  exact ⟨A,e⟩

theorem seq_iff [NoMaxOrder θ.ToType] (g : E.GuessGraph d D P) :
    Diamond.Sequence_d (E.val θ) S P D ↔ GuessesRelative E.HasSubset (E.row θ S) d := by
  rw [Diamond.sequence_iff]
  constructor
  · rintro ⟨_,sub,h⟩
    refine ⟨?_,?_⟩
    · intro i
      obtain ⟨A,e⟩ := g.get i
      rw [← g.read _ _ e]
      exact fun _ m => E.point_lt.mp (sub _ _ e _ m)
    rintro _ ⟨A,a,rfl⟩ _ ⟨C,c,rfl⟩ hc
    obtain ⟨z,zc,zs,y,e,t⟩ := h _ _ a ((E.full_club_iff c).mpr hc)
    obtain ⟨i,rfl⟩ := E.points (c _ zc)
    exact ⟨i,⟨zs,(g.read _ _ e).symm.trans ((E.trace_iff a (g.sub e) i).mp t)⟩,zc⟩
  rintro ⟨s,h⟩
  refine ⟨g.fn,?_,?_⟩
  · intro z A e b m
    obtain ⟨i,rfl⟩ := E.points (g.fn.bound_l e).1
    obtain ⟨j,rfl⟩ := E.points (g.sub e _ m)
    exact E.point_lt.mpr (s i ((Set.ext_iff.mp (g.read _ _ e) j).mp m))
  intro A C a c
  obtain ⟨i,⟨is',t⟩,ic⟩ := h (E.row θ A) ⟨A,a,rfl⟩
    (E.row θ C) ⟨C,c.1.1,rfl⟩ ((E.full_club_iff c.1.1).mp c)
  obtain ⟨y,e⟩ := g.get i
  exact ⟨_,ic,is',y,e,(E.trace_iff a (g.sub e) i).mpr ((g.read _ _ e).trans t)⟩

end GuessGraph

theorem diamond_iff [NoMaxOrder θ.ToType] (S : M.Domain) :
    Diamond.Exists_d (E.val θ) S ↔ DiamondRelative E.HasSubset E.HasGraph (E.row θ S) := by
  constructor
  · rintro ⟨P,D,pow,seq⟩
    have g := E.guess_rows pow seq.1
    exact ⟨_,⟨D,P,g⟩,g.seq_iff.mp seq⟩
  rintro ⟨d,⟨D,P,g⟩,h⟩
  exact ⟨P,D,g.power,g.seq_iff.mpr h⟩

end Ordinals

end InfinitaryCombinatorics.Constructible
