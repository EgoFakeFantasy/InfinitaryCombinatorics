import Formalizations.CHBracket.IndexRows
import Formalizations.CHBracket.PoolSmall
import Formalizations.CHBracket.MeasureAbove
import Formalizations.CHBracket.IndexedBounds

/-!
# A base of ground measure sets closed under new small intersections

Keep the members of the original measure containing some final
segment of a fixed measure-one set. The cutoffs can be chosen in
the extension, even for a new family of size at most aleph one.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

open Axiomatization Axiomatization.Inside

variable {S : Structure.{1}} in
set_predicate TailIn_d / tailIn_m (L Y b) in S := ⟪∀ x ∈ L, b ∈ x → x ∈ Y⟫

def BaseAt (L : M.Domain) (D : A.N.Domain) :=
  M.mem L t.T.W.D ∧ ∀ Y, A.N.mem Y D ↔ A.N.mem Y (A.e t.T.W.D) ∧
    ∃ b, A.N.mem b (A.e A.length) ∧ TailIn_d (S := A.N) (A.e L) Y b

variable {L X F : M.Domain} {D H : A.N.Domain}

theorem choose_base (l : M.mem L t.T.W.D) : ∃ D, t.BaseAt L D := by
  have z := ZFC.models_zf_l A.map.zfc
  let U := A.e t.T.W.D
  let k := A.e A.length
  let B := A.e L
  obtainₛ D, q := ⟪Y ∈ U | ∃ b ∈ k, tailIn_sat_l(B,Y,b)⟫
  exact ⟨D,l,q⟩

namespace BaseAt
variable {t : A.Setup d c} (g : t.BaseAt L D)
include g

theorem included : A.N.MemberSubset D (A.e t.T.W.D) :=
  fun _ m => ((g.2 _).mp m).1

theorem bound (s : A.N.MemberSubset H D) (u : A.SmallFamily H) :
    ∃ β, M.mem β A.length ∧
      ∀ x, M.mem x L → M.mem β x → ∀ Y, A.N.mem Y H → A.N.mem (A.e x) Y := by
  let ρ := (Definable.nilEnv (A.e L)).push (A.e L)
  let φ : BinarySchema 1 := { code := closedₛ tailIn_m (.bound 2) (.bound 1) .newest }
  have read Y b : φ.denote ρ Y b ↔ TailIn_d (S := A.N) (A.e L) Y b :=
    readₛ tailIn_sat_l ((ρ.push Y).push b) (.bound 2) (.bound 1) .newest
  obtain ⟨T,ts,tm,_,h⟩ := Pool.choose_small A.map.zfc A.map.first.1 u φ ρ _ read
    (fun Y m => ((g.2 Y).mp (s _ m)).2)
  obtain ⟨β,k,j⟩ := A.small_bound ts tm
  refine ⟨_,k,fun x n i Y y => ?_⟩
  obtain ⟨b,m,l⟩ := h _ y
  obtain ⟨a,r,rfl⟩ := (A.map.full _ _).mp (j _ m)
  exact l _ (A.mem_iff.mpr n)
    (A.mem_iff.mpr ((t.T.W.ord.mem ((t.T.W.internal _ g.1).2 _ n)).transitive _ i _ r))

theorem large :
    LargeSets_d (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) D := by
  constructor
  · intro Y y
    obtain ⟨U,h,rfl⟩ := (A.map.full _ _).mp (g.included _ y)
    obtain ⟨i,m⟩ := t.T.W.positive h
    have k := (t.T.W.internal _ h).2
    refine ⟨fun j a => ?_,A.e i,A.mem_iff.mpr m,A.mem_iff.mpr (k _ m)⟩
    obtain ⟨x,n,rfl⟩ := (A.map.full _ _).mp a
    exact A.mem_iff.mpr (k x n)
  intro H B s b u w
  obtain ⟨β,k,r⟩ := g.bound s u
  obtain ⟨γ,j,e⟩ := A.small_bound b w
  obtain ⟨δ,z,a,v⟩ := larger_below t.T.W.zf t.T.W.start k j
  obtain ⟨Y,h,p⟩ := t.T.W.final_segment g.1 z
  refine ⟨A.e Y,(g.2 _).mpr ⟨A.mem_iff.mpr h,_,A.mem_iff.mpr z,?_⟩,?_,?_⟩
  · intro x m f
    obtain ⟨i,n,rfl⟩ := (A.map.full _ _).mp m
    exact A.mem_iff.mpr ((p _).mpr ⟨n,A.mem_iff.mp f⟩)
  · intro U y x m
    obtain ⟨i,n,rfl⟩ := (A.map.full _ _).mp m
    obtain ⟨l,f⟩ := (p _).mp n
    exact r _ l ((t.T.W.ord.mem ((t.T.W.internal _ h).2 _ n)).transitive _ f _ a) U y
  intro i m x n
  obtain ⟨i,f,rfl⟩ := (A.map.full _ _).mp (e _ m)
  obtain ⟨x,l,rfl⟩ := (A.map.full _ _).mp n
  exact A.mem_iff.mpr ((t.T.W.ord.mem ((t.T.W.internal _ h).2 _ l)).transitive _
    ((p _).mp l).2 _ ((t.T.W.ord.mem z).transitive _ v _ f))

end BaseAt


structure Restricted (X D : A.N.Domain) : Prop where
  sub : A.N.MemberSubset D (A.e t.T.W.D)
  large : LargeSets_d (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) D
  keeps : ∀ Y, A.N.mem Y X → A.N.mem Y (A.e t.T.W.D) → A.N.mem Y D

theorem restrict_by (g : t.BaseAt L D)
    (h : ∀ Y, M.mem Y X → M.mem Y t.T.W.D →
      ∃ i, M.mem i A.length ∧ ∀ x, M.mem x L → M.mem i x → M.mem x Y) :
    t.Restricted (A.e X) D := by
  refine ⟨g.included,g.large,fun Y m u => ?_⟩
  obtain ⟨B,b,rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨i,a,e⟩ := h _ b (A.mem_iff.mp u)
  refine (g.2 _).mpr ⟨u,_,A.mem_iff.mpr a,fun x n v => ?_⟩
  obtain ⟨z,l,rfl⟩ := (A.map.full _ _).mp n
  exact A.mem_iff.mpr (e _ l (A.mem_iff.mp v))

theorem source_base (h : t.T.M₀.Indexed A.length X F) :
    ∃ D, t.Restricted (A.e X) D := by
  obtain ⟨L,l,r⟩ := t.T.W.diagonal_list h.codes h.unique
  obtain ⟨D,g⟩ := t.choose_base l
  refine ⟨_,t.restrict_by g (fun Y m u => ?_)⟩
  obtain ⟨i,a,e⟩ := h.total _ m
  exact ⟨_,a,r i Y a e u⟩

theorem power_base (h : t.T.M₁.Indexed A.length X F) :
    ∃ D, t.Restricted (A.e X) D := by
  obtain ⟨L,l,r⟩ := t.T.A.diagonal_list h.codes h.unique
  obtain ⟨D,g⟩ := t.choose_base l
  refine ⟨_,t.restrict_by g (fun Y m u => ?_)⟩
  obtain ⟨i,a,e⟩ := h.total _ m
  exact ⟨_,a,r i Y a e u⟩


def Offers (D : A.N.Domain) (R : M.Domain → Prop) :=
  ∃ W, M.mem W t.T.W.D ∧ A.N.mem (A.e W) D ∧ ∀ x, M.mem x W → R x

theorem BaseAt.offer {t : A.Setup d c} (g : t.BaseAt L D)
    {B : M.Domain} {R : M.Domain → Prop} (s : M.MemberSubset L B)
    (h : Lifted.Eventually (κ := A.length) B R) : t.Offers D R := by
  obtain ⟨i,k,q⟩ := h
  obtain ⟨Y,l,e⟩ := t.T.W.final_segment g.1 k
  refine ⟨Y,l,(g.2 _).mpr ⟨A.mem_iff.mpr l,_,A.mem_iff.mpr k,?_⟩,?_⟩
  · intro x m a
    obtain ⟨j,u,rfl⟩ := (A.map.full _ _).mp m
    exact A.mem_iff.mpr ((e _).mpr ⟨u,A.mem_iff.mp a⟩)
  intro x m
  obtain ⟨a,b⟩ := (e _).mp m
  exact q x (s _ a) b

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
