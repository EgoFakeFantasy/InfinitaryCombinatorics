import Formalizations.UniversalNull.OpenPresentation
import Formalizations.UniversalNull.RandomFunctor

/-! The complete category algebra of a Baire space. Continuous open maps
give complete homomorphisms, including inclusions of open components. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    [BaireSpace X] [BaireSpace Y] [BaireSpace Z]


def CatBA (X : Type*) [TopologicalSpace X] [MeasurableSpace X] := ↥(events (residual X))

instance catComplete : CompleteBooleanAlgebra (CatBA X) := residualBA (X := X)

def catIso (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [BaireSpace X] :
    CatBA X ≃o events (residual X) := OrderIso.refl _

def region {U : Set X} (h : IsOpen U) : CatBA X := event _ U h.measurableSet

theorem region_rep (p : CatBA X) : ∃ U : Set X, ∃ h : IsOpen U, region h = p := by
  obtain ⟨s,m,rfl⟩ := event_rep (residual X) p
  obtain ⟨V,h,e⟩ := m.residualEq_isOpen
  exact ⟨V,h,Subtype.ext (Germ.coe_eq.mpr (e.mono fun _ h => propext h.symm))⟩

variable {U V : Set X}

theorem region_ne (h : IsOpen U) : region h ≠ ⊥ ↔ U.Nonempty := by
  constructor
  · intro n
    by_contra no
    obtain rfl := not_nonempty_iff_eq_empty.mp no
    exact n rfl
  intro t eq
  have l : ∀ᶠ x in residual X, x ∈ U → False :=
    (event_le _ (hs := h.measurableSet) (ht := MeasurableSet.empty)).mp eq.le
  obtain ⟨x,hx,k⟩ := (dense_of_mem_residual l).inter_open_nonempty _ h t
  exact k hx

theorem region_mono (h : IsOpen U) (k : IsOpen V) (l : U ⊆ V) : region h ≤ region k :=
  (event_le (residual X) (hs := h.measurableSet) (ht := k.measurableSet)).mpr
    (Eventually.of_forall fun _ => @l _)

theorem region_inter (h : IsOpen U) (k : IsOpen V) :
    region (h.inter k) = region h ⊓ region k := rfl

theorem region_disjoint (h : IsOpen U) (k : IsOpen V) :
    Disjoint (region h) (region k) ↔ Disjoint U V := by
  rw [disjoint_iff,← region_inter,← not_iff_not,← ne_eq,region_ne,not_disjoint_iff_nonempty_inter]

theorem region_ext {p q : CatBA X}
    (h : ∀ V : Set X, ∀ k : IsOpen V, Disjoint p (region k) ↔ Disjoint q (region k)) : p = q := by
  have eq (z) : Disjoint p z ↔ Disjoint q z := by
    obtain ⟨_,k,rfl⟩ := region_rep z
    apply h
  exact le_antisymm (disjoint_compl_right_iff.mp ((eq _).mpr disjoint_compl_right))
    (disjoint_compl_right_iff.mp ((eq _).mp disjoint_compl_right))

theorem region_eq (h : IsOpen U) (k : IsOpen V) (e : U = V) :
    region h = region k := by subst V; rfl

theorem region_dense (p : CatBA X) (n : p ≠ ⊥) :
    ∃ U : Set X, ∃ h : IsOpen U, U.Nonempty ∧ region h = p := by
  obtain ⟨U,h,rfl⟩ := region_rep p
  exact ⟨U,h,(region_ne h).mp n,rfl⟩

theorem region_below (h : IsOpen U) (k : IsClopen V) : region h ≤ region k.2 ↔ U ⊆ V := by
  rw [← disjoint_compl_right_iff]
  exact (region_disjoint h k.compl.2).trans disjoint_compl_right_iff

structure OpenArrow (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] where
  map : X → Y
  cont : Continuous map
  op : IsOpenMap map

variable (d : OpenArrow X Y)

def OpenArrow.back : BoundedLatticeHom (CatBA Y) (CatBA X) :=
  pull d.map d.cont.measurable (tendsto_residual_of_isOpenMap d.cont d.op)

theorem OpenArrow.back_open {V : Set Y} (h : IsOpen V) :
    d.back (region h) = region (h.preimage d.cont) := rfl

theorem OpenArrow.adj_open (h : IsOpen U) (y : CatBA Y) :
    region (d.op U h) ≤ y ↔ region h ≤ d.back y := by
  obtain ⟨V,k,e⟩ := region_rep yᶜ
  rw [← disjoint_compl_right_iff,← disjoint_compl_right_iff (x := region h),
    show (d.back y)ᶜ = d.back yᶜ from by
      obtain ⟨S,m,rfl⟩ := event_rep (residual Y) y
      rfl,← e,d.back_open]
  exact (region_disjoint (d.op _ h) k).trans (Set.disjoint_image_left.trans
    (region_disjoint h (k.preimage d.cont)).symm)

theorem OpenArrow.adj_exists : ∃ π, GaloisConnection π d.back := by
  choose U h e using fun x : CatBA X => region_rep x
  refine ⟨fun x => region (d.op _ (h x)),fun x y => ?_⟩
  exact (d.adj_open (h x) y).trans (by rw [e])

def OpenArrow.up : CompleteLatticeHom (CatBA Y) (CatBA X) :=
  column _ _ d.adj_exists.choose_spec

theorem OpenArrow.up_open {V : Set Y} (h : IsOpen V) :
    d.up (region h) = region (h.preimage d.cont) := rfl

theorem OpenArrow.project_open (h : IsOpen U) :
    project d.up (region h) = region (d.op U h) := by
  apply le_antisymm
  · exact (project_le _).mpr ((d.adj_open h _).mp le_rfl)
  exact (d.adj_open h _).mpr (le_map_project d.up _)

theorem OpenArrow.inj (s : Function.Surjective d.map) : Function.Injective d.up := by
  apply reflects_bot d.up.toBoundedLatticeHom
  intro v e
  by_contra n
  obtain ⟨V,h,⟨y,hy⟩,rfl⟩ := region_dense v n
  obtain ⟨x,rfl⟩ := s y
  exact (region_ne (h.preimage d.cont)).mpr ⟨x,hy⟩ e

theorem OpenArrow.comp (f : OpenArrow Y Z) (e : OpenArrow X Z)
    (he : ∀ x, e.map x = f.map (d.map x)) : e.up = d.up.comp f.up := by
  apply CompleteLatticeHom.ext
  intro z
  obtain ⟨U,h,rfl⟩ := region_rep z
  apply region_eq (h.preimage e.cont) ((h.preimage f.cont).preimage d.cont)
  ext x
  simp [he]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
