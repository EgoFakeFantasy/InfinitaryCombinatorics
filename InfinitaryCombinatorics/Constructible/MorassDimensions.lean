import InfinitaryCombinatorics.Constructible.MorassInL
import InfinitaryCombinatorics.Constructible.NativeStatement

/-! # Size bounds on the native witnesses

The only cardinal agreement needed for the usual external
`MorassDiagram.Simplified` is at the top. To count restrictions,
map them into the small ordinal bounding the coded fibre. This
does not count the arbitrary extensions off their source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {κ : Cardinal.{u}}
variable {α θ : Ordinal.{u}} {D : M.Domain}

theorem Ordinals.small_of_codes {ι : Type u} {F : M.Domain}
    (size : Few_d (pairs E.zf) (E.val κ.ord) F) (g : ι → M.Domain)
    (mem : ∀ i, M.mem (g i) F) (inj : Function.Injective g) : #ι < κ := by
  obtain ⟨a,m,f,h⟩ := size
  obtain ⟨β,lt,rfl⟩ := (E.members _ _).mp m
  have get (i : ι) : ∃ y : β.ToType, Rd_entry_d (g i) (E.point y) f := by
    obtain ⟨b,n,r⟩ := h.1.2.2 _ (mem i)
    obtain ⟨y,rfl⟩ := E.points n
    exact ⟨y,r⟩
  choose p val using get
  refine lt_of_le_of_lt ?_ (lt_ord.mp lt)
  rw [← mk_toType]
  exact ⟨⟨p,fun i j e => inj (h.2 _ _ _ (val i) (e.symm ▸ val j))⟩⟩

theorem top_typein (α : Ordinal.{u}) :
    typein (α := (Order.succ α).ToType) (· < ·) ⊤ = α := by
  rw [← enum_succ_eq_top, typein_enum]

theorem Ordinals.top_point (E : Ordinals.{u,v} M) (α : Ordinal.{u}) :
    E.point (⊤ : (Order.succ α).ToType) = E.val α :=
  congrArg E.val (top_typein α)

namespace Chart
variable (C : Chart E D (Order.succ κ.ord) θ) (laws : C.Laws) (dims : C.Dimensions)

/-- A row is an initial segment. Its native order type recovers its
internal width, even before any size bound has been set. -/
theorem width_eq_type {H : Ordinal.{u}} (B : Chart E D H θ) (i : H.ToType) :
    B.width i = E.val (typeLT (B.L i)) := by
  let e : (B.L i) ≤i θ.ToType :=
    ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩,fun a b h =>
      ⟨⟨b,B.lower i (show b < a.val from h).le a.property⟩,rfl⟩⟩
  have val (x : B.L i) : E.point x.val = E.val (typein (α := B.L i) (· < ·) x) :=
    congrArg E.val (typein_apply e x)
  apply E.zf.1.eq_of_same_members
  intro z
  rw [E.members]
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := B.labels m
    exact ⟨_,typein_lt_type _ (⟨x,hx⟩ : B.L i),val ⟨x,hx⟩⟩
  rintro ⟨β,l,rfl⟩
  obtain ⟨x,rfl⟩ := typein_surj _ l
  rw [← val x]
  exact x.property

include dims in
theorem level_small {i : (Order.succ κ.ord).ToType} (hi : i < ⊤) : #(C.L i) < κ := by
  obtain ⟨β,l,w⟩ := dims.1 i (E.top_point κ.ord ▸ E.point_lt.mpr hi)
  have t := E.injective ((C.width_eq_type i).symm.trans w)
  change (typeLT (C.L i)).card < κ
  rw [t]
  exact lt_ord.mp l

include dims in
theorem restricted_small (base : Base E.zf (E.val omega0) (E.val κ.ord))
    {i j : (Order.succ κ.ord).ToType} (ij : i < j) (jt : j < ⊤) :
    #((C.native laws).restrictions i j) < κ := by
  have d := C.write laws
  have h := E.ordinal (Order.succ κ.ord)
  have jk : M.mem (E.point j) (E.val κ.ord) := E.top_point κ.ord ▸ E.point_lt.mpr jt
  obtain ⟨F,fib,size⟩ := d.light base h (E.le.mpr (Order.lt_succ _).le)
    (C.frame laws dims).2.1 jk _ _ (C.cell j) _ (E.point_lt.mpr ij)
  have get (r : (C.native laws).restrictions i j) :
      ∃ f, M.mem f F ∧ ∀ x : C.L i, Rd_entry_d (E.point x.val) (E.point (r.val x)) f := by
    obtain ⟨r,φ,⟨f,m,p⟩,e⟩ := r
    subst r
    exact ⟨f,(fib _).mpr m.2,fun x => p _ x.property⟩
  choose g mem val using get
  apply Ordinals.small_of_codes (E := E) size g mem
  intro a b eq
  apply Subtype.ext
  funext x
  have fn := C.functions ij ((fib _).mp (mem a))
  exact E.point_inj (Transitions.value_unique fn (val a x) (eq.symm ▸ val b x))

include dims in
theorem top_order_type :
    type (fun x y : C.L ⊤ => x < y) = θ :=
  E.injective ((C.width_eq_type ⊤).symm.trans (dims.2 _ (E.top_point κ.ord)))

end Chart

namespace Universe

/-- Open this namespace to use `N.Simplified` on the row indices. -/
scoped instance successorOrderBot (α : Ordinal.{u}) : OrderBot (Order.succ α).ToType :=
  WellFoundedLT.toOrderBot _

/-- A represented native simplified morass determines the dimensions
of its code. Neither the widths nor their bounds need to be resupplied. -/
theorem dimensions_of_simplified
    {N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType}
    {C : Chart E D (Order.succ κ.ord) (Order.succ κ).ord}
    (p : C.Presents N) (s : N.Simplified κ) : C.Dimensions := by
  have wd (i) : C.width i = E.val (typeLT (N.L i)) := by
    rw [C.width_eq_type,p.levels i]
  constructor
  · intro i m
    have lt : i < ⊤ := E.point_lt.mp (by rw [E.top_point]; exact m)
    exact ⟨typeLT (N.L i),lt_ord.mpr (s.narrow i lt).2,wd i⟩
  intro i hi
  have eq : i = ⊤ := E.point_inj (hi.trans (E.top_point _).symm)
  subst i
  exact (wd ⊤).trans (congrArg E.val s.terminal)

/-- At the ambient successor, the original native predicate and the
object predicate correspond on a fixed code, including the map counts. -/
theorem simplified_native_iff (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (base : Base E.zf (E.val omega0) (E.val κ.ord)) :
    Simplified_d (pairs E.zf) (E.val κ.ord) (E.val (Order.succ κ).ord) D ↔
      ∃ N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType,
        N.Simplified κ ∧ ∃ C : Chart E D (Order.succ κ.ord) (Order.succ κ).ord,
          C.Presents N := by
  rw [simplified_code_iff base (ord_mono (Order.lt_succ κ).le)]
  constructor
  · rintro ⟨_,C,p,dims⟩
    have laws := p.laws
    have q := C.presents laws
    refine ⟨C.native laws,?_,C,q⟩
    exact ⟨reg,unc,top_typein κ.ord,C.lower,laws.root _ (by
      rintro ⟨i,m⟩
      exact (not_lt_of_ge bot_le) m),C.top_order_type dims,
      fun i m => ⟨laws.inhabited i,C.level_small dims m⟩,
      fun _ _ a b => C.restricted_small laws dims base a b,q.fork⟩
  rintro ⟨N,s,C,p⟩
  exact ⟨N,C,p,dimensions_of_simplified p s⟩

/-- With agreement at the successor, the represented witness meets the
full native size and splitting conditions, with a single code in L. -/
theorem simplified_morass_of_successor (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (agree : SuccessorInL κ.ord (Order.succ κ).ord) :
    ∃ N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType,
      N.Simplified κ ∧ ∃ D, ∃ C : Chart inner D (Order.succ κ.ord) (Order.succ κ).ord,
        C.Presents N ∧ C.Dimensions := by
  have h := RegularInL.of_cardinal unc reg
  obtain ⟨D,d⟩ := (native_morass_iff h agree).mp (morass_in_L h agree)
  obtain ⟨N,s,C,p⟩ := (simplified_native_iff unc reg h.base).mp d
  exact ⟨N,s,D,C,p,dimensions_of_simplified p s⟩

theorem kurepa_of_successor (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (agree : SuccessorInL κ.ord (Order.succ κ).ord) :
    ∃ N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType,
      N.Simplified κ ∧ (N.tree ⊤).Kurepa := by
  obtain ⟨N,p,_⟩ := simplified_morass_of_successor unc reg agree
  exact ⟨N,p,p.kurepa⟩

/-- If every set is constructible, the diagram gives a Kurepa tree
at each regular uncountable cardinal. -/
theorem simplified_morass_of_all (all : AllConstructible.{u})
    (unc : ℵ₀ < κ) (reg : κ.IsRegular) :
    ∃ N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType,
      N.Simplified κ ∧ (N.tree ⊤).Kurepa :=
  kurepa_of_successor unc reg (successor_of_all all κ)

end Universe
end InfinitaryCombinatorics.Constructible
