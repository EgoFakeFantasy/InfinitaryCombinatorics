import InfinitaryCombinatorics.Constructible.MorassTriangles

/-! # Zero, successor and limit indices

The index and label types are small native representatives of the
two ordinals. The tests agree on every index, including zero.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

namespace Ordinals
variable (E : Ordinals.{u,v} M) {i j : H.ToType}

theorem at_zero (j : H.ToType) :
    (∀ a, ¬ M.mem a (E.point j)) ↔ ¬ ∃ i, i < j := by
  constructor
  · rintro h ⟨i,ij⟩
    exact h _ (E.point_lt.mpr ij)
  intro h a m
  obtain ⟨i,ij,_⟩ := E.below m
  exact h ⟨i,ij⟩

theorem last : M.SuccessorOf (E.point j) (E.point i) ↔ LastBefore i j := by
  constructor
  · intro s
    refine ⟨E.point_lt.mp s.predecessor_mem,fun k kj => ?_⟩
    rcases pred_cases E.zf s (E.point_lt.mpr kj) with e|m
    · exact (E.point_inj e).le
    exact (E.point_lt.mp m).le
  intro a z
  constructor
  · intro m
    obtain ⟨k,kj,rfl⟩ := E.below m
    rcases (a.2 k kj).eq_or_lt with rfl|l
    · exact .inr fun _ => Iff.rfl
    exact .inl (E.point_lt.mpr l)
  rintro (m|e)
  · obtain ⟨k,ki,rfl⟩ := E.below m
    exact E.point_lt.mpr (ki.trans a.1)
  exact (E.zf.1.eq_of_same_members _ _ e).symm ▸ E.point_lt.mpr a.1

theorem no_last (l : M.IsLimitOrdinal (E.point j)) : ¬ ∃ i, LastBefore i j := by
  rintro ⟨i,a⟩
  obtain ⟨_,m,n⟩ := l.2.2 _ (E.point_lt.mpr a.1)
  obtain ⟨k,kj,rfl⟩ := E.below m
  exact (a.2 _ kj).not_gt (E.point_lt.mp n)

theorem point_limit (ij : i < j) (h : ¬ ∃ k, LastBefore k j) :
    M.IsLimitOrdinal (E.point j) := by
  rcases limit_or_next E.zf ((E.ordinal H).mem (E.point_mem j)) (E.point_lt.mpr ij)
    with l|⟨k,s⟩
  · exact l
  obtain ⟨a,_,rfl⟩ := E.below s.predecessor_mem
  exact (h ⟨a,E.last.mp s⟩).elim

end Ordinals

namespace Chart
variable (C : Chart E D H θ)
variable {i j k : H.ToType} {x y z : θ.ToType} {g t r : M.Domain}
variable {f l m : θ.ToType → θ.ToType}

theorem root_iff :
    (∃ e, (∀ a, ¬ M.mem a e) ∧ M.SuccessorOf (C.width i) e) ↔
    ∃ x, C.L i = {x} := by
  constructor
  · rintro ⟨e,h,s⟩
    obtain ⟨x,hx,rfl⟩ := C.labels s.predecessor_mem
    refine ⟨x,Set.ext fun y => ⟨fun hy => ?_,?_⟩⟩
    · exact E.point_inj ((pred_cases E.zf s hy).resolve_right (h _))
    rintro (rfl : y = x)
    exact hx
  rintro ⟨x,e⟩
  have hx : x ∈ C.L i := e.symm ▸ mem_singleton x
  have eq {z} (m : M.mem z (C.width i)) : z = E.point x := by
    obtain ⟨y,hy,rfl⟩ := C.labels m
    rw [e] at hy
    exact congrArg E.point (mem_singleton_iff.mp hy)
  have empty a (m : M.mem a (E.point x)) : False :=
    KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (eq ((C.ord i).transitive _ hx _ m) ▸ m)
  refine ⟨_,empty,fun z => ⟨fun m => .inr ?_,?_⟩⟩
  · exact (eq m) ▸ fun _ => Iff.rfl
  rintro (m|h)
  · exact (empty _ m).elim
  exact (E.zf.1.eq_of_same_members _ _ h).symm ▸ hx

end Chart

end InfinitaryCombinatorics.Constructible
