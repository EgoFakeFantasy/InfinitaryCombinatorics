import InfinitaryCombinatorics.Principles.Square
import SquareConstructible

/-! # Native ordinal indices for object-language sets

The single condition on the ordinal coding describes **all** members
of a coded ordinal. We will instantiate it both in the small graph
universe and in its constructible inner model. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

structure Ordinals (M : Structure.{v}) where
  zf : M.Models ZF
  val : Ordinal.{u} → M.Domain
  members : ∀ α x, M.mem x (val α) ↔ ∃ β < α, x = val β

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β θ : Ordinal.{u}}

theorem into (h : α < β) : M.mem (E.val α) (E.val β) :=
  (E.members β _).mpr ⟨α,h,rfl⟩

theorem injective : Function.Injective E.val := by
  suffices ∀ {a b}, E.val a = E.val b → a ≤ b from
    fun _ _ h => le_antisymm (this h) (this h.symm)
  intro a b e
  exact le_of_not_gt fun l => KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (e ▸ E.into l)

theorem lt : M.mem (E.val α) (E.val β) ↔ α < β := by
  refine ⟨fun m => ?_, E.into⟩
  obtain ⟨a,h,e⟩ := (E.members _ _).mp m
  exact E.injective e ▸ h

theorem le : M.MemberSubset (E.val α) (E.val β) ↔ α ≤ β := by
  constructor
  · exact fun s => le_of_not_gt fun g =>
      KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (s _ (E.into g))
  intro h x m
  obtain ⟨a,g,rfl⟩ := (E.members _ _).mp m
  exact E.into (g.trans_le h)

theorem transitive (α : Ordinal.{u}) : M.TransitiveSet (E.val α) := by
  intro x m
  obtain ⟨β,g,rfl⟩ := (E.members _ _).mp m
  exact E.le.mpr g.le

theorem ordinal (α : Ordinal.{u}) : M.IsOrdinal (E.val α) := by
  refine (KP.ord0_iff_l (ZF.modelsKP E.zf)).mp ⟨E.transitive _,?_,?_⟩
  · intro x m
    obtain ⟨β,_,rfl⟩ := (E.members _ _).mp m
    exact E.transitive β
  intro x m y n
  obtain ⟨β,_,rfl⟩ := (E.members _ _).mp m
  obtain ⟨γ,_,rfl⟩ := (E.members _ _).mp n
  rcases lt_trichotomy β γ with h|rfl|h
  · exact .inr (.inl (E.into h))
  · exact .inl rfl
  exact .inr (.inr (E.into h))

def point {θ : Ordinal.{u}} (x : θ.ToType) : M.Domain :=
  E.val (typein (α := θ.ToType) (· < ·) x)

theorem point_mem (x : θ.ToType) : M.mem (E.point x) (E.val θ) :=
  E.into (typein_lt_self x)

theorem point_inj : Function.Injective (E.point (θ := θ)) :=
  fun _ _ e => typein_injective _ (E.injective e)

theorem point_lt {x y : θ.ToType} : M.mem (E.point x) (E.point y) ↔ x < y :=
  E.lt.trans (typein_lt_typein _)

theorem points {z : M.Domain} (m : M.mem z (E.val θ)) :
    ∃ x : θ.ToType, z = E.point x := by
  obtain ⟨α,h,rfl⟩ := (E.members _ _).mp m
  have k : α < typeLT θ.ToType := by simpa only [type_toType] using h
  obtain ⟨x,rfl⟩ := typein_surj _ k
  exact ⟨x,rfl⟩

theorem below {z : M.Domain} {x : θ.ToType} (m : M.mem z (E.point x)) :
    ∃ y < x, z = E.point y := by
  obtain ⟨y,rfl⟩ := E.points (E.transitive _ _ (E.point_mem x) _ m)
  exact ⟨y,E.point_lt.mp m,rfl⟩

theorem successor (α : Ordinal.{u}) : M.SuccessorOf (E.val (Order.succ α)) (E.val α) := by
  intro z
  constructor
  · intro m
    obtain ⟨β,h,rfl⟩ := (E.members _ _).mp m
    rcases (Order.lt_succ_iff.mp h).eq_or_lt with rfl|l
    · exact .inr fun _ => Iff.rfl
    exact .inl (E.into l)
  rintro (m|e)
  · exact E.le.mpr (Order.lt_succ _).le _ m
  exact (E.zf.1.eq_of_same_members _ _ e).symm ▸ E.into (Order.lt_succ _)

theorem omega : M.IsOmega (E.val omega0) := by
  have empty (z : M.Domain) : ¬ M.mem z (E.val 0) := by
    intro m
    obtain ⟨_,lt,_⟩ := (E.members _ _).mp m
    exact (not_lt_of_ge bot_le) lt
  have step (n : ℕ) : M.SuccessorOf (E.val n.succ) (E.val n) := by
    rw [Nat.cast_succ]
    exact E.successor _
  refine ⟨⟨⟨_,empty,E.into omega0_pos⟩,?_⟩,?_⟩
  · intro z m
    obtain ⟨α,g,rfl⟩ := (E.members _ _).mp m
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp g
    exact ⟨_,step n,E.into (natCast_lt_omega0 _)⟩
  intro S ind z m
  obtain ⟨α,g,rfl⟩ := (E.members _ _).mp m
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp g
  clear g m
  induction n with
  | zero =>
    obtain ⟨a,h,k⟩ := ind.1
    have eq : a = E.val 0 :=
      E.zf.1.eq_of_same_members _ _ fun x => iff_of_false (h x) (empty x)
    simpa only [Nat.cast_zero,eq] using k
  | succ n ih =>
    obtain ⟨b,t,r⟩ := ind.2 _ ih
    have eq : b = E.val n.succ := E.zf.1.eq_of_same_members _ _ fun x =>
      (t x).trans ((step n x).symm)
    exact eq ▸ r

end Ordinals

end InfinitaryCombinatorics.Constructible
