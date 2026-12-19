import InfinitaryCombinatorics.Constructible.AllOrdinals

/-! # Initial ordinals and successors as computed by L

An injection between the native representatives counts in L exactly
when the set of its ordered pairs belongs to L. Thus native quantifiers
can range over all ordinals, even if L computes different cardinals. -/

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

def injection (f : α.ToType ↪ β.ToType) : SG_set.{u} :=
  graph (fun i => ordinals.point i) (fun i => ordinals.point (f i))

def InjectsInL (α β : Ordinal.{u}) : Prop :=
  ∃ f : α.ToType ↪ β.ToType, L_d (M := V) (injection f)

theorem injection_eq {F : L.{u}.Domain} (h : Fn0_d (inner.val α) (inner.val β) F)
    (f : α.ToType ↪ β.ToType)
    (r : ∀ i, Rd_entry_d (inner.point i) (inner.point (f i)) F) :
    F.val = injection f := by
  apply zf.1.eq_of_same_members
  intro z
  change V.mem z F.val ↔ V.mem z
    (collect fun i => pair (ordinals.point i) (ordinals.point (f i)))
  erw [full,mem_collect]
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨x,xa,y,_,k⟩ := h.1 p m
    obtain ⟨i,rfl⟩ := inner.points xa
    have e : Rd_entry_d (inner.point i) y F := ⟨p,k,m⟩
    obtain rfl := Transitions.value_unique h e (r i)
    exact ⟨i,kpair_unique_l V zf.1
      ((l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k) (pair_spec _ _)⟩
  rintro ⟨i,rfl⟩
  obtain ⟨p,k,m⟩ := r i
  exact ⟨p,m,kpair_unique_l V zf.1
    ((l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k) (pair_spec _ _)⟩

theorem injection_graph {F : L.{u}.Domain} (f : α.ToType ↪ β.ToType)
    (eq : F.val = injection f) :
    L.IsSetInjectionFromTo (pairs innerZF) F (inner.val α) (inner.val β) := by
  have get (p : L.{u}.Domain) (pf : L.mem p F) :
      ∃ i, KPair_d L p (inner.point i) (inner.point (f i)) := by
    have u : V.mem p.val (injection f) := eq ▸ (show V.mem p.val F.val from pf)
    have m : V.mem p.val (collect fun i => pair (ordinals.point i) (ordinals.point (f i))) := u
    obtain ⟨i,e⟩ := (mem_collect _ _).mp m
    refine ⟨i,(l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mpr ?_⟩
    rw [e]
    exact pair_spec _ _
  have code {x y} (e : Rd_entry_d x y F) :
      ∃ i, x = inner.point i ∧ y = inner.point (f i) := by
    obtain ⟨p,k,m⟩ := e
    obtain ⟨i,t⟩ := get _ m
    exact ⟨i,kpair_injective_l L k t⟩
  have fn : Fn0_d (inner.val α) (inner.val β) F := by
    refine ⟨?_,?_,?_⟩
    · intro p m
      obtain ⟨i,k⟩ := get p m
      exact ⟨_,inner.point_mem i,_,inner.point_mem (f i),k⟩
    · intro x xa
      obtain ⟨i,rfl⟩ := inner.points xa
      have m : V.mem (pair (ordinals.point i) (ordinals.point (f i))) (injection f) :=
        (mem_collect _ _).mpr ⟨i,rfl⟩
      obtain ⟨p,t,e⟩ := (full F _).mp (eq.symm ▸ m)
      refine ⟨_,inner.point_mem (f i),p,(l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mpr ?_,t⟩
      rw [e]
      exact pair_spec _ _
    intro x _ y _ z _ e t
    obtain ⟨i,rfl,rfl⟩ := code e
    obtain ⟨k,b,rfl⟩ := code t
    rw [inner.point_inj b]
  refine ⟨fn0_function_l (ZF.modelsKP innerZF) fn,?_⟩
  intro x y z e t
  obtain ⟨i,rfl,rfl⟩ := code e
  obtain ⟨k,rfl,b⟩ := code t
  rw [f.injective (inner.point_inj b)]

theorem injects_iff (α β : Ordinal.{u}) :
    L.CardinalLessOrEqual (pairs innerZF) (inner.val α) (inner.val β) ↔ InjectsInL α β := by
  constructor
  · rintro ⟨F,fn,inj⟩
    have get (i : α.ToType) : ∃ j : β.ToType,
        Rd_entry_d (inner.point i) (inner.point j) F := by
      obtain ⟨a,m,e⟩ := fn.2.2 _ (inner.point_mem i)
      obtain ⟨j,rfl⟩ := inner.points m
      exact ⟨j,e⟩
    choose f r using get
    have p : Function.Injective f := fun x y h =>
      inner.point_inj (inj _ _ _ (r x) (h.symm ▸ r y))
    have e := injection_eq (fn0_of_function_l (ZF.modelsKP innerZF) fn) ⟨f,p⟩ r
    exact ⟨⟨f,p⟩,e ▸ F.property⟩
  rintro ⟨f,h⟩
  exact ⟨⟨_,h⟩,injection_graph f rfl⟩

end Universe

end InfinitaryCombinatorics.Constructible
