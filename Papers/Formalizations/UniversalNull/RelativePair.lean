import Formalizations.UniversalNull.RealSeparation
import Formalizations.UniversalNull.GroveFrame

/-! Identify the two-copy test for inequality of names with a dense
open bit disagreement on pairs of labels over the common prefix. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

abbrev PairSlots := Unit ⊕ Unit

def pairL : CompleteLatticeHom T (TupleBA f PairSlots) :=
  (tupleMap f (inLeft Unit Unit)).comp (asComplete (tupleSingle f))

def pairR : CompleteLatticeHom T (TupleBA f PairSlots) :=
  (tupleMap f (inRight Unit Unit)).comp (asComplete (tupleSingle f))

theorem single_project (t : T) :
    project (tupleBase f Unit) (tupleSingle f t) = project f t := by
  have h (r : R) : project (tupleBase f Unit) (tupleSingle f t) ≤ r ↔ project f t ≤ r := by
    rw [project_le,← tupleSingle_over,(tupleSingle f).le_iff_le,project_le]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem pair_morphism (c : Columns f f) :
    ∃ j : CompleteLatticeHom (ProductBA f f) (TupleBA f PairSlots),
      Function.Injective j ∧ (∀ t, j (c.left t) = pairL f t) ∧
      ∀ t, j (c.right t) = pairR f t := by
  let β : Dynamics (TupleBA f PairSlots) :=
    ⟨fun _ => OrderIso.refl _,fun _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨g,gi,l,r,_⟩ := fixed_rectangle_column c (pairL f) (pairR f) β
    (fun _ _ => rfl) (fun _ _ => rfl) (by
      intro t u
      simp only [pairL,pairR,CompleteLatticeHom.comp_apply,asComplete_apply]
      rw [tuple_zero,single_project,single_project,compatible_rectangle,inf_comm t,
        ← project_inf_eq_bot,inf_comm (project f u)]) (by
      intro v n _
      obtain ⟨x,y,m,h⟩ := tuple_dense f v n
      obtain ⟨t,rfl⟩ := (tupleSingle f).surjective x
      obtain ⟨u,rfl⟩ := (tupleSingle f).surjective y
      exact ⟨t,u,m,h⟩)
  exact ⟨g,gi,l,r⟩

variable (x : ℕ → T)

theorem pair_unequal (c : Columns f f) (h : equalReal x c.left c.right = ⊥) :
    equalReal x (pairL f) (pairR f) = ⊥ := by
  obtain ⟨g,_,l,r⟩ := pair_morphism f c
  have eq := congrArg g h
  simp only [equalReal,_root_.map_iInf,SupHomClass.map_sup,InfHomClass.map_inf,l,r,
    BotHomClass.map_bot] at eq
  exact eq

def different (u v : Point T) := ∃ n, ¬ (u (x n) ↔ v (x n))

def sideYes (i : PairSlots) (t : T) : Set (FibrePoint f PairSlots) :=
  {z | z.slot i t}

theorem side_open (i : PairSlots) (t : T) : IsOpen (sideYes f i t) :=
  (trace_open _).preimage (FibrePoint.slot_cont f i)

def pairSame (t : T) : Set (FibrePoint f PairSlots) :=
  (sideYes f (.inl ()) t ∩ sideYes f (.inr ()) t) ∪
    (sideYes f (.inl ()) tᶜ ∩ sideYes f (.inr ()) tᶜ)

theorem pairSame_open (t : T) : IsOpen (pairSame f t) :=
  ((side_open _ _ _).inter (side_open _ _ _)).union
    ((side_open _ _ _).inter (side_open _ _ _))

theorem pairSame_value (t : T) :
    region (pairSame_open f t) =
      (pairL f t ⊓ pairR f t) ⊔ (pairL f tᶜ ⊓ pairR f tᶜ) := rfl

theorem pair_dense (c : Columns f f) (h : equalReal x c.left c.right = ⊥) :
    Dense {z : FibrePoint f PairSlots | different x (z.slot (.inl ())) (z.slot (.inr ()))} := by
  rw [dense_iff_inter_open]
  intro U hU n
  by_contra no
  apply (region_ne hU).mpr n
  apply bot_unique
  rw [← pair_unequal f x c h,equalReal]
  refine le_iInf fun k => ?_
  rw [← pairSame_value]
  apply region_mono
  intro z hz
  have d : z.slot (.inl ()) (x k) ↔ z.slot (.inr ()) (x k) :=
    Classical.byContradiction fun a => no ⟨z,hz,k,a⟩
  by_cases m : z.slot (.inl ()) (x k)
  · exact Or.inl ⟨m,d.mp m⟩
  exact Or.inr ⟨show z.slot (.inl ()) (x k)ᶜ by rw [map_compl']; exact m,
    show z.slot (.inr ()) (x k)ᶜ by rw [map_compl']; exact mt d.mpr m⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
