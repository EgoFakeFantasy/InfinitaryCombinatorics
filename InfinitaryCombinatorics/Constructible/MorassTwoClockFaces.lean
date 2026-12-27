import InfinitaryCombinatorics.Constructible.MorassTwoClockRows
import InfinitaryCombinatorics.Constructible.MorassTwoNativeChange

/-! # The native pullback equations for every selected row

The equivalence keeps the table, level sequence and graph codes.
Each final or intermediate arrow has its own increasing map on
the actual widths.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {Γ C F V N R : M.Domain} {B : OrdinalDiagram κ κ} {Q : OrdinalCone B γ}
  {P : κ.ToType ↪o ξ.ToType} {T : γ.ToType ↪o η.ToType}
  {W : κ.ToType → Ordinal.{u}} {U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType}

def ClockFaces (E : Ordinals.{u,v} M) (F d : M.Domain)
    {B : OrdinalDiagram κ κ} (Q : OrdinalCone B γ)
    (P : κ.ToType ↪o ξ.ToType) (T : γ.ToType ↪o η.ToType)
    (W : κ.ToType → Ordinal.{u}) (U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType) : Prop :=
  (∀ i n, StemLeg_d F (E.val κ) (E.val ξ) d (E.point (P i)) (E.val ξ) n →
    ∃ v : (W i).ToType ↪o η.ToType, E.Represents n v ∧
      ∀ x y, v x = T y ↔ ∃ z, U₀ i z = x ∧ Q.leg i z = y) ∧
  ∀ i j (ij : i < j) n, StemLeg_d F (E.val κ) (E.val ξ) d (E.point (P i)) (E.point (P j)) n →
    ∃ v : (W i).ToType ↪o (W j).ToType, E.Represents n v ∧
      ∀ x y, v x = U₀ j y ↔ ∃ z, U₀ i z = x ∧ B.leg i j ij z = y

theorem ReadsClock.faces_iff (read : E.ReadsClock F p t R B P T W U₀)
    (cone : E.ReadsCone Γ C B Q) (st : Stage E.zf F N) (xn : M.mem (E.val ξ) N) :
    ClockSquares_d C (E.val κ) F (E.val ξ) d p t R ↔ E.ClockFaces F d Q P T W U₀ := by
  constructor
  · rintro ⟨endpoints,links⟩
    constructor
    · intro i n w
      obtain ⟨_,_,ir,ca,rr⟩ := read.rows i
      obtain ⟨_,cx⟩ := read.target
      obtain ⟨_,m,mm⟩ := cone.leg i
      obtain ⟨_,v⟩ := represents_iff.mpr (st.arrow xn ca cx w.1)
      exact ⟨_,v,(rr.mark_pullback mm v read.last).mp
        (endpoints _ _ _ _ _ (read.levels.2 i) ir m w)⟩
    intro i j ij n w
    obtain ⟨_,_,ir,ca,rr⟩ := read.rows i
    obtain ⟨_,_,js,cb,ss⟩ := read.rows j
    obtain ⟨_,m,mm⟩ := cone.chain.leg i j ij
    have bn := st.down xn (E.point_mem (P j))
    obtain ⟨_,v⟩ := represents_iff.mpr (st.arrow bn ca cb w.1)
    exact ⟨_,v,(rr.mark_pullback mm v ss).mp
      (links _ _ _ _ _ _ _ _ (read.levels.2 i) (read.levels.2 j) ir js m w)⟩
  rintro ⟨endpoints,links⟩
  constructor
  · intro i a r m n ia ir l w
    obtain ⟨k,rfl,rfl⟩ := read.levels.pair ia
    obtain ⟨_,v,sq⟩ := endpoints k n w
    exact ((read.row ir).mark_pullback (cone.represents l) v read.last).mpr sq
  intro i j a b r s m n ia jb ir js l w
  obtain ⟨k,rfl,rfl⟩ := read.levels.pair ia
  obtain ⟨o,rfl,rfl⟩ := read.levels.pair jb
  obtain ⟨_,v,sq⟩ := links k o (E.point_lt.mp l.1) n w
  exact ((read.row ir).mark_pullback (cone.chain.represents l) v (read.row js)).mpr sq

end Ordinals
end InfinitaryCombinatorics.Constructible
