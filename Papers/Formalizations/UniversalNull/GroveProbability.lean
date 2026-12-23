import Formalizations.UniversalNull.OpenDemands
import Formalizations.UniversalNull.TupleProbability

/-! A strict quotient probability on the forest over its common prefix.
Mix the finite grid readings. The spare slot supplies a label in the
same fibre off the finite set of keys. -/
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
variable (hi : Function.Injective f)


abbrev Board (k : ℕ × ℕ) := Option (Grid k.1 k.2)

def gridSlot (k : ℕ × ℕ) (y : Input) : Board k :=
  if h : y.1 < k.1 then some (⟨y.1,h⟩,(code k.2 y).2) else none

def paint (k : ℕ × ℕ) (z : FibrePoint f (Board k)) : Grove f :=
  ⟨z.root,⟨z.slot ∘ gridSlot k⟩,fun y => z.agree _⟩

theorem paint_inside (x : Grove f) (r : R) (q : Box (Point T)) (h : x ∈ Grove.patch r q) :
    ∃ k, ∃ p : FibreRow R T (Board k), p.val f ≠ ⊥ ∧
      ∀ z ∈ p.block f, paint f k z ∈ Grove.patch r q := by
  let k := (q.width,q.depth)
  let adr : Board k → Input := fun i => i.elim (0,fun _ => false) cellAt
  let p : FibreRow R T (Board k) := ⟨r,fun i => ⟨_,q.cl (adr i)⟩⟩
  refine ⟨k,p,(region_ne _).mpr ⟨Grove.gather f x adr,h.1,fun i => h.2 _⟩,?_⟩
  intro z hz
  refine ⟨hz.1,fun y => ?_⟩
  have m : z.slot (gridSlot k y) ∈ q.row (adr (gridSlot k y)) := hz.2 _
  change z.slot (gridSlot k y) ∈ q.row y
  by_cases e : y.1 < q.width
  · have he : code q.depth (adr (gridSlot k y)) = code q.depth y := by
      simp only [k,gridSlot,dif_pos e]
      exact put_mem (⟨q.depth,y.1,(code q.depth y).2⟩ : Cell) (fun _ => false)
    rwa [← q.const _ _ he]
  rw [q.away y (le_of_not_gt e)]
  exact mem_univ _

theorem pinned_eq {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (g h : BoundedLatticeHom A B) (l : ∀ x, g x ≤ h x) (x : A) : h x = g x := by
  have e := l xᶜ
  rw [map_compl',map_compl',compl_le_compl_iff_le] at e
  exact le_antisymm e (l x)

theorem paint_states :
    ∃ θ : ∀ k, BoundedLatticeHom (GroveBA f) (TupleBA f (Board k)),
      (∀ k r, θ k (Grove.base f r) = tupleBase f (Board k) r) ∧
        ∀ v, v ≠ ⊥ → ∃ k, θ k v ≠ ⊥ := by
  choose θ s using fun k => open_substitute (paint f k)
  have low (k r) : tupleBase f (Board k) r ≤ θ k (Grove.base f r) :=
    s k ((trace_open r).preimage Grove.root_cont)
      ((trace_open r).preimage (FibrePoint.root_cont f)) (fun _ h => h)
  refine ⟨θ,fun k => pinned_eq (tupleBase f (Board k)).toBoundedLatticeHom
    ((θ k).comp (Grove.base f).toBoundedLatticeHom) (low k),?_⟩
  intro v n
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v n
  obtain ⟨r,q,hq,l⟩ := h x hx
  obtain ⟨k,p,t,e⟩ := paint_inside f x r q hq
  exact ⟨k,fun no => t (bot_unique ((s k h (p.block_open f) (fun z hz => l (e z hz))).trans_eq no))⟩

include hi in
theorem grove_probability (p : Over f) : Nonempty (Over (Grove.base f)) := by
  obtain ⟨θ,old,hit⟩ := paint_states f
  let w (k) := Classical.choice (tuple_probability f hi p (Board k))
  let r (k) (v : GroveBA f) := project (tupleBase f (Board k)) (θ k v)
  let z k (x : Point R) (v : GroveBA f) := (w k).val x (θ k v)
  have st (k) : StrictName (r k) (z k) :=
    ⟨fun x => ((w k).property.charge x).pull (θ k),
      fun v => (w k).property.read _,fun v => (w k).property.support _⟩
  let j := CompleteLatticeHom.id R
  have sat (a : R) : (⨆ _ : Unit, (OrderIso.refl R) a) = j (project j a) := by
    have e : project j a = a := project_map j Function.injective_id a
    simp [e,j]
  obtain ⟨q,hq⟩ := family_orbit j (Grove.base f) (fun _ : Unit => OrderIso.refl R) sat
    r z st (by
      intro k v
      apply (project_le _).mpr
      change θ k v ≤ tupleBase f _ (project (Grove.base f) v)
      rw [← old]
      exact OrderHomClass.mono _ (le_map_project _ _)) (by
      intro v n
      obtain ⟨k,m⟩ := hit v n
      exact ⟨k,fun e => m (bot_unique (((project_le _).mp e.le).trans_eq (BotHomClass.map_bot _)))⟩)
  exact ⟨⟨q,hq⟩⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
