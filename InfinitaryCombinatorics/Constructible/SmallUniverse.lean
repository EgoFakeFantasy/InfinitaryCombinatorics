import InfinitaryCombinatorics.Constructible.OrdinalCardinals
import YesMetaZFC.Model.SmallGraph.ZFC

/-! # Ordinal and function codes in the YesMetaZFC small graph model

The indices of a collected family stay in Type u. A graph on these
indices is made of actual Kuratowski pairs in that model. -/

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

abbrev V := sg_structure.{u}

theorem zf : V.{u}.Models ZF := ZFC.models_zf_l sg_project_zfc

variable {ι : Type u}

def collect (f : ι → SG_set.{u}) : SG_set.{u} :=
  Classical.choose (SG_set.small_collect f)

theorem mem_collect (f : ι → SG_set.{u}) (z : SG_set.{u}) :
    V.mem z (collect f) ↔ ∃ i, z = f i :=
  Classical.choose_spec (SG_set.small_collect f) z

def encode : Ordinal.{u} → SG_set.{u} :=
  wellFounded_lt.fix fun α rec =>
    collect (fun i : α.ToType => rec _ (typein_lt_self i))

theorem encode_eq (α : Ordinal.{u}) :
    encode α = collect (fun i : α.ToType => encode (typein (α := α.ToType) (· < ·) i)) :=
  wellFounded_lt.fix_eq _ α

theorem mem_encode (α : Ordinal.{u}) (z : SG_set.{u}) :
    V.mem z (encode α) ↔ ∃ β < α, z = encode β := by
  rw [encode_eq α,mem_collect]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,typein_lt_self x,rfl⟩
  rintro ⟨β,k,rfl⟩
  have h : β < typeLT α.ToType := by simpa only [type_toType] using k
  obtain ⟨x,e⟩ := typein_surj _ h
  exact ⟨x,congrArg encode e.symm⟩

def ordinals : Ordinals.{u,u+1} V.{u} :=
  ⟨zf,encode,mem_encode⟩

def pair (x y : SG_set.{u}) : SG_set.{u} :=
  Classical.choose ((pairs zf).total x y)

theorem pair_spec (x y : SG_set.{u}) : KPair_d V (pair x y) x y :=
  Classical.choose_spec ((pairs zf).total x y)

def graph (f g : ι → SG_set.{u}) : SG_set.{u} :=
  collect fun i => pair (f i) (g i)

theorem entry (f g : ι → SG_set.{u}) (x y : V.{u}.Domain) :
    Rd_entry_d x y (graph f g) ↔ ∃ i, x = f i ∧ y = g i := by
  constructor
  · rintro ⟨z,k,m⟩
    obtain ⟨i,rfl⟩ := (mem_collect _ z).mp m
    exact ⟨i,kpair_injective_l _ k (pair_spec _ _)⟩
  rintro ⟨i,rfl,rfl⟩
  exact ⟨_,pair_spec _ _,(mem_collect _ _).mpr ⟨i,rfl⟩⟩

theorem function {f g : ι → SG_set.{u}} {A B : V.{u}.Domain}
    (inj : Function.Injective f) (dom : ∀ x, V.mem x A ↔ ∃ i, x = f i)
    (cod : ∀ i, V.mem (g i) B) : Fn0_d A B (graph f g) := by
  refine ⟨?_,?_,?_⟩
  · intro p m
    obtain ⟨i,rfl⟩ := (mem_collect _ p).mp m
    exact ⟨f i,(dom _).mpr ⟨i,rfl⟩,g i,cod i,pair_spec _ _⟩
  · intro x m
    obtain ⟨i,rfl⟩ := (dom _).mp m
    exact ⟨_,cod i,(entry _ _ _ _).mpr ⟨i,rfl,rfl⟩⟩
  intro x _ a _ b _ e h
  obtain ⟨i,rfl,rfl⟩ := (entry _ _ _ _).mp e
  obtain ⟨k,d,rfl⟩ := (entry _ _ _ _).mp h
  exact congrArg g (inj d)

end Universe

end InfinitaryCombinatorics.Constructible
