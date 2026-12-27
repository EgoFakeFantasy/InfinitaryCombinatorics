import InfinitaryCombinatorics.Constructible.MorassTwoInstalled

/-! # Finite sets of gaps on native towers

The output uses a single drawing for both the old row and the new
right step. Internal finiteness and all cardinal bounds stay in
the object model. The codes of the two tables, the arrow and the
embedding are the same in both directions.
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
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Coordinates
variable (E : Coordinates M)
variable {κ D₀ N₀ U₀ H₀ j a i X F N W R k l b c t n : M.Domain}

def NativeCutWitness (κ D₀ U₀ j a i X F N W R k l b c t n : M.Domain) : Prop :=
  M.mem c κ ∧ M.SuccessorOf N c ∧ M.SuccessorOf R l ∧
  NarrowLevels_d F N κ ∧ (∀ x, M.mem x R → Light_d (pairs E.zf) κ W x) ∧
  Keeps_d D₀ U₀ j F W ∧
    ∃ A B P : E.Axis.{v}, E.val A = N ∧ E.val B = R ∧ E.val P = κ ∧
      ∃ C : Drawing E F A P, ∃ S : Stages C.native B.ToType, C.ReadsFamily W S.θ S.F ∧
        ∃ u v w : B.ToType, ∃ x : A.ToType, u < v ∧ LastBefore v w ∧ x < S.θ u ∧
          E.point u = j ∧ E.point v = k ∧ E.point w = l ∧ E.point x = i ∧
          E.point (S.θ u) = a ∧ E.point (S.θ v) = b ∧ E.point (S.θ w) = c ∧
          C.ReadsEntrance W S u v w x X t n

theorem cut_witness_iff (ok : M.IsOrdinal κ) (src : E.NativeTower κ D₀ N₀ U₀ H₀ j a)
    (ia : M.mem i a) :
    CutWitness_d (pairs E.zf) κ D₀ U₀ j a i X F N W R k l b c t n ↔
    E.NativeCutWitness κ D₀ U₀ j a i X F N W R k l b c t n := by
  constructor
  · rintro ⟨jk,lk,tower,kept,⟨_,v⟩,installed,gaps⟩
    obtain ⟨_,cj⟩ := ((E.tower_iff ok).mpr src).2.2.2.2.2.2.2.1
    have u := (kept.1 _ (.inl rfl) _ _).mpr cj
    obtain ⟨ck,nc,rl,low,light,A,B,P,rfl,rfl,rfl,C,S,read,z,rfl,rfl⟩ :=
      (E.tower_iff ok).mp tower
    obtain ⟨y,yz,rfl⟩ := E.below lk.predecessor_mem
    obtain ⟨p,py,rfl⟩ := E.below jk
    obtain rfl := read.width u
    obtain rfl := read.width v
    obtain ⟨x,xp,rfl⟩ := E.below ia
    exact ⟨ck,nc,rl,low,light,kept,A,B,P,rfl,rfl,rfl,C,S,read,p,y,z,x,py,E.last.mp lk,
      xp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(read.installed_iff py xp).mp ⟨installed,gaps⟩⟩
  rintro ⟨ck,nc,rl,low,light,kept,A,B,P,rfl,rfl,rfl,C,S,read,p,y,z,x,py,yz,xp,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
  exact ⟨E.point_lt.mpr py,E.last.mpr yz,(E.tower_iff (E.ordinal P)).mpr
      ⟨ck,nc,rl,low,light,A,B,P,rfl,rfl,rfl,C,S,read,z,rfl,rfl⟩,
    kept,read.cell y,(read.installed_iff py xp).mpr h⟩

theorem NativeTower.finite_entrance {w : M.Domain} (base : Base E.zf w κ)
    (src : E.NativeTower κ D₀ N₀ U₀ H₀ j a) (ia : M.mem i a)
    (fin : Finite_d (pairs E.zf) w X) (lab : EntranceLabels_d D₀ i X) :
    ∃ F N W R k l b c t n, E.NativeCutWitness κ D₀ U₀ j a i X F N W R k l b c t n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,w⟩ := ((E.tower_iff base.ord).mpr src).finite_entrance base ia fin lab
  exact ⟨_,_,_,_,_,_,_,_,_,_,(E.cut_witness_iff base.ord src ia).mp w⟩

end Coordinates
end InfinitaryCombinatorics.Constructible
