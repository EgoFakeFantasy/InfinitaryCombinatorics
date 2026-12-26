import Formalizations.CHBracket.Normalize
import Formalizations.CHBracket.Graph

/-!
# Interleaving a countable set of coordinates

The minimum is kept separate. The remaining protected coordinates
are coded using an arbitrary bijection with their countably many
digit positions. No assumption on their countable order type is made.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable [OrderBot Λ]

structure Coordinates (Λ : Type) [LinearOrder Λ] [OrderBot Λ] where
  tail : Set Λ
  omit_first : ⊥ ∉ tail
  code : ℕ ≃ (↥tail × ℕ)

namespace Coordinates

def make (U : Set Λ) (small : U.Countable) (ne : U.Nonempty) (away : ⊥ ∉ U) :
    Coordinates Λ := by
  have : Countable U := small.to_subtype
  have : Nonempty U := ne.to_subtype
  exact ⟨U,away,(Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 ℕ).trans
    (Cardinal.mk_eq_aleph0 (↥U × ℕ)).symm)).some⟩

variable (K : Coordinates Λ)

instance : Countable K.tail :=
  Function.Injective.countable (f := fun i : K.tail => K.code.symm (i,0))
    fun _ _ h => congrArg Prod.fst (K.code.symm.injective h)

def schedule (n : ℕ) : K.tail := (K.code n).1

theorem fair : Fair K.schedule := by
  intro i n
  by_contra! bad
  let f (k : ℕ) := K.code.symm (i,k)
  have small (k) : f k < n := lt_of_not_ge fun h =>
    bad (f k) h (by simp [schedule,f])
  let g (k : ℕ) : Fin n := ⟨f k,small k⟩
  have inj : Function.Injective g :=
    fun _ _ e => congrArg Prod.snd (K.code.symm.injective (congrArg Fin.val e))
  exact (Cardinal.mk_nat ▸ (Cardinal.mk_le_of_injective inj) : Cardinal.aleph0 ≤ Cardinal.mk (Fin n))
    |>.not_gt (Cardinal.lt_aleph0_of_finite _)

def support := insert (⊥ : Λ) K.tail

theorem count : K.support.Countable := (Set.to_countable K.tail).insert _

def view (x : A Λ) : Z := (x ⊥,fun m => x (K.schedule m).val (K.code m).2)

theorem cont : Continuous K.view :=
  (continuous_apply _).prodMk (continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _))

def put (x : A Λ) (z : Z) : A Λ := fun i =>
  if i = ⊥ then z.1 else
  if e : i ∈ K.tail then fun n => z.2 (K.code.symm (⟨i,e⟩,n)) else x i

@[simp] theorem head (x : A Λ) (z : Z) : K.put x z ⊥ = z.1 := by
  simp [put]

theorem tail_bit (x : A Λ) (z : Z) (i : K.tail) (n : ℕ) :
    K.put x z i.val n = z.2 (K.code.symm (i,n)) := by
  have ne : i.val ≠ ⊥ := fun e => K.omit_first (e ▸ i.property)
  simp only [put,ite_eq_right ne,dite_eq_left i.property]

theorem outside (x : A Λ) (z : Z) (i : Λ) (off : i ∉ K.support) : K.put x z i = x i := by
  have e := not_or.mp (mt mem_insert_iff.mpr off)
  simp [put,e.1,e.2]

@[simp] theorem view_put (x : A Λ) (z : Z) : K.view (K.put x z) = z := by
  refine Prod.ext (K.head _ _) (funext fun m => ?_)
  exact (K.tail_bit x z (K.schedule m) (K.code m).2).trans
    (congrArg z.2 (K.code.symm_apply_apply _))

theorem put_view (x y : A Λ) {i : Λ} (hi : i ∈ K.support) : K.put x (K.view y) i = y i := by
  rcases mem_insert_iff.mp hi with rfl|l
  · exact K.head _ _
  funext n
  rw [K.tail_bit x _ ⟨i,l⟩]
  simp [view,schedule]

theorem put_cont {Y : Type} [TopologicalSpace Y] {u : Y → A Λ} {v : Y → Z}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun y => K.put (u y) (v y)) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ K.support
  · rcases mem_insert_iff.mp h with rfl|l
    · simp only [head]; exact hv.fst
    exact continuous_pi fun n => by
      simp only [K.tail_bit _ _ ⟨i,l⟩]
      exact (continuous_apply _).comp hv.snd
  simp only [K.outside _ _ _ h]
  exact (continuous_apply _).comp hu

theorem onto : Function.Surjective K.view := fun z => ⟨_,K.view_put default z⟩

theorem through {i : Λ} {x y : A Λ} (eq : Same i x y) {j : K.tail} (l : j.val ≤ i) :
    Through K.schedule j (K.view x).2 (K.view y).2 :=
  fun m hm => congrFun (eq _ (le_trans (show (K.schedule m).val ≤ j.val from hm) l)) _

/-- Apply the embedding only to the selected coordinates. -/
def lift (f : Z → Z) (x : A Λ) := K.put x (f (K.view x))

theorem lift_tri {f : Z → Z} (h : Iterated K.schedule f) : Tri (K.lift f) where
  cont := K.put_cont continuous_id (h.cont.comp K.cont)
  atCut := by
    intro x y i
    have read : K.view (K.lift f x) = f (K.view x) := K.view_put _ _
    have read' : K.view (K.lift f y) = f (K.view y) := K.view_put _ _
    constructor
    · intro e
      have hd : (K.view x).1 = (K.view y).1 := (h.first _ _).mp (by
        rw [← read,← read']
        exact e ⊥ bot_le)
      intro j l
      by_cases hj : j ∈ K.support
      · rcases mem_insert_iff.mp hj with rfl|hj
        · exact hd
        have t := K.through e (j := ⟨j,hj⟩) l
        rw [read,read'] at t
        have out := (h.atCut _ _ hd _).mp t
        funext n
        have v := out (K.code.symm (⟨j,hj⟩,n)) (by simp [schedule])
        simpa [view,schedule] using v
      have l' := e j l
      simpa only [lift,K.outside _ _ _ hj] using l'
    intro e j l
    have hd : (K.view x).1 = (K.view y).1 := e _ bot_le
    by_cases hj : j ∈ K.support
    · rcases mem_insert_iff.mp hj with rfl|hj
      · simp only [lift,head]
        exact (h.first _ _).mpr hd
      have t := (h.atCut _ _ hd ⟨j,hj⟩).mpr (K.through e l)
      funext n
      unfold lift
      rw [K.tail_bit x _ ⟨j,hj⟩,K.tail_bit y _ ⟨j,hj⟩]
      exact t _ (by simp [schedule])
    simp only [lift,K.outside _ _ _ hj,e _ l]

end Coordinates

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
