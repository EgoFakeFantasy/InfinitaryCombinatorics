import InfinitaryCombinatorics.Constructible.MorassTranslation

/-! # A native reading of the existential sentence

We keep the code D in the specified model throughout. The index type
contains the terminal row. Every lower width is represented by an
ordinal strictly below the specified base.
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

variable {α : Ordinal.{u}}

namespace Chart

def Dimensions (C : Chart E D (Order.succ α) θ) : Prop :=
  (∀ i, M.mem (E.point i) (E.val α) → ∃ δ < α, C.width i = E.val δ) ∧
  ∀ i, E.point i = E.val α → C.width i = E.val θ

theorem frame (C : Chart E D (Order.succ α) θ) (h : C.Laws) (b : C.Dimensions) :
    Frame_d (E.val α) (E.val θ) D := by
  have top := (E.successor α).predecessor_mem
  refine ⟨⟨_,E.successor α,C.write h⟩,?_,?_⟩
  · intro x m w A c
    have n := E.transitive _ _ top _ m
    obtain ⟨i,rfl⟩ := E.points n
    obtain ⟨δ,l,v⟩ := b.1 i m
    rw [(C.table.eq n c (C.cell i)).1,v]
    exact E.into l
  obtain ⟨j,e⟩ := E.points top
  refine ⟨C.incoming j,?_⟩
  rw [← b.2 j e.symm,e]
  exact C.cell j

theorem of_frame (a : α ≤ θ) (s : Frame_d (E.val α) (E.val θ) D) :
    ∃ C : Chart E D (Order.succ α) θ, C.Laws ∧ C.Dimensions := by
  obtain ⟨⟨h,hk,d⟩,bound,A,t⟩ := s
  have eq : h = E.val (Order.succ α) :=
    E.zf.1.eq_of_same_members _ _ fun z => (hk z).trans (E.successor α z).symm
  subst h
  choose w B c using fun i : (Order.succ α).ToType => d.1.cell (E.point_mem i)
  have last {i} (e : E.point i = E.val α) : w i = E.val θ :=
    (d.1.eq (E.point_mem i) (c i) (e.symm ▸ t)).1
  have sub i : M.MemberSubset (w i) (E.val θ) := by
    rcases pred_cases E.zf (E.successor α) (E.point_mem i) with e|m
    · rw [last e]
      exact fun _ r => r
    exact (E.ordinal θ).transitive _ (E.le.mpr a _ (bound _ m _ _ (c i)))
  let C : Chart E D (Order.succ α) θ :=
    ⟨w,B,d.1,c,fun i => (d.row (E.point_mem i) (c i)).1,sub,
      fun {i j _} ij r => ((d.row (E.point_mem j) (c j)).map (E.point_lt.mpr ij) (c i) r).fn⟩
  exact ⟨C,C.read d,fun i m => (E.members α _).mp (bound _ m _ _ (c i)),fun _ e => last e⟩

end Chart

def Realized (E : Ordinals.{u,v} M) (α θ : Ordinal.{u}) : Prop :=
  ∃ D, ∃ C : Chart E D (Order.succ α) θ, C.Laws ∧ C.Dimensions

theorem realized_iff (b : Base E.zf (E.val omega0) (E.val α)) (a : α ≤ θ) :
    Realized E α θ ↔ Exists_d (pairs E.zf) (E.val α) (E.val θ) := by
  constructor
  · rintro ⟨D,C,h,d⟩
    exact ⟨D,(frame_iff b).mp (C.frame h d)⟩
  rintro ⟨D,h⟩
  exact ⟨D,Chart.of_frame a ((frame_iff b).mpr h)⟩

end InfinitaryCombinatorics.Constructible
