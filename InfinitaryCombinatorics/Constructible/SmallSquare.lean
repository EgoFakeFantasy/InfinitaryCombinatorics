import InfinitaryCombinatorics.Constructible.SquareRows
import InfinitaryCombinatorics.Constructible.SmallUniverse

/-! # Exact coding in the full universe

Every native sequence has a graph on precisely the nonzero limit
points, and every native injection between ordinals has an internal
graph. This is where the full small graph model is used. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

open YesMetaZFC.Model.SmallGraph

namespace Universe
variable {θ α β : Ordinal.{u}} {κ : Cardinal.{u}}

theorem card_le_iff :
    V.CardinalLessOrEqual (pairs zf) (ordinals.val α) (ordinals.val β) ↔ α.card ≤ β.card := by
  refine ⟨ordinals.card_le,?_⟩
  intro h
  rw [← mk_toType,← mk_toType] at h
  obtain ⟨i⟩ := h
  let f := fun x : α.ToType => ordinals.point x
  let g := fun x : α.ToType => ordinals.point (i x)
  have dom (a) : V.mem a (ordinals.val α) ↔ ∃ x, a = f x :=
    ⟨ordinals.points, by rintro ⟨x,rfl⟩; exact ordinals.point_mem _⟩
  have fn : Fn0_d (ordinals.val α) (ordinals.val β) (graph f g) :=
    function ordinals.point_inj dom (fun _ => ordinals.point_mem _)
  refine ⟨_,fn0_function_l (ZF.modelsKP zf) fn,?_⟩
  intro x y z e k
  obtain ⟨a,rfl,rfl⟩ := (entry f g _ _).mp e
  obtain ⟨b,rfl,t⟩ := (entry f g _ _).mp k
  exact congrArg f (i.injective (ordinals.point_inj t))

theorem hartogs (κ : Cardinal.{u}) :
    V.IsHartogsNumber (pairs zf) (ordinals.val (Order.succ κ).ord) (ordinals.val κ.ord) := by
  obtain ⟨θ,b,t⟩ := ordinals.hartogs_index κ
  rcases b.eq_or_lt with e|l
  · exact e ▸ t
  have le : θ.card ≤ κ.ord.card := by
    rw [card_ord]
    exact Order.lt_succ_iff.mp (lt_ord.mp l)
  have m := (t.2 _ (ordinals.ordinal _)).mpr (card_le_iff.mpr le)
  exact (KP.mem_irrefl_d (ZF.modelsKP zf) _ m).elim

def subset (A : Set θ.ToType) : SG_set.{u} :=
  collect fun i : A => ordinals.point i.val

theorem mem_subset (A : Set θ.ToType) (z : V.{u}.Domain) :
    V.mem z (subset A) ↔ ∃ i ∈ A, z = ordinals.point i := by
  refine (mem_collect _ _).trans ⟨?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,rfl⟩
  rintro ⟨i,m,rfl⟩
  exact ⟨⟨i,m⟩,rfl⟩

theorem row_subset (A : Set θ.ToType) : ordinals.row θ (subset A) = A := by
  ext x
  change V.mem (ordinals.point x) (subset A) ↔ x ∈ A
  rw [mem_subset]
  exact ⟨fun ⟨_,m,e⟩ => (ordinals.point_inj e).symm ▸ m,fun m => ⟨_,m,rfl⟩⟩

abbrev Limits (θ : Ordinal.{u}) := PcfProject.StrictLimitPoints (univ : Set θ.ToType)

def sequence (C : θ.ToType → Set θ.ToType) : SG_set.{u} :=
  graph (fun x : Limits θ => ordinals.point x.val) (fun x => subset (C x.val))

theorem sequence_graph (C : θ.ToType → Set θ.ToType) :
    ∃ S P, ordinals.Graph C S (sequence C) P := by
  obtain ⟨S,s⟩ := limits zf _ (ordinals.ordinal θ)
  obtain ⟨P,p⟩ := ZF.exists_powerSet zf (ordinals.val θ)
  let f := fun x : Limits θ => ordinals.point x.val
  let g := fun x : Limits θ => subset (C x.val)
  have dom (a) : V.mem a S ↔ ∃ x, a = f x := by
    constructor
    · intro m
      obtain ⟨x,rfl⟩ := ordinals.points ((s a).mp m).1
      exact ⟨⟨x,(ordinals.at_limit s x).mp m⟩,rfl⟩
    rintro ⟨x,rfl⟩
    exact (ordinals.at_limit s _).mpr x.property
  have cod (x) : V.mem (g x) P := by
    apply (p _).mpr
    intro z m
    obtain ⟨i,_,rfl⟩ := (mem_subset _ _).mp m
    exact ordinals.point_mem i
  refine ⟨S,P,s,p,function (fun _ _ e => Subtype.ext (ordinals.point_inj e)) dom cod,?_⟩
  intro x A e
  obtain ⟨i,t,rfl⟩ := (entry f g _ _).mp e
  obtain rfl := ordinals.point_inj t
  exact row_subset _

theorem represents (C : θ.ToType → Set θ.ToType) : ordinals.Represented C := by
  obtain ⟨S,P,g⟩ := sequence_graph C
  exact ⟨S,_,P,g⟩

theorem holds_iff (α θ : Ordinal.{u}) :
    Holds (ordinals.val α) (ordinals.val θ) ↔
      ∃ C : θ.ToType → Set θ.ToType, ShortClubs α C := by
  rw [ordinals.holds_iff]
  exact ⟨fun ⟨C,_,h⟩ => ⟨C,h⟩,fun ⟨C,h⟩ => ⟨C,represents C,h⟩⟩

/-- The native predicate, at the actual native successor. -/
theorem jensenSquare_iff (κ : Cardinal.{u}) :
    JensenSquare κ ↔ Holds (ordinals.val κ.ord) (ordinals.val (Order.succ κ).ord) :=
  (holds_iff _ _).symm

end Universe

end InfinitaryCombinatorics.Constructible
