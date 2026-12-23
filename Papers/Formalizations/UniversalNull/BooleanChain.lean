import Formalizations.UniversalNull.RelativeStrict

/-! Directed systems of complete Boolean embeddings. A condition in
the direct limit names a stage and a positive event at that stage. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [Preorder κ] {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]

structure BooleanChain {κ : Type u} [Preorder κ]
    (B : κ → Type u) [∀ j, CompleteBooleanAlgebra (B j)] where
  step : ∀ {i j : κ}, i ≤ j → CompleteLatticeHom (B i) (B j)
  inj : ∀ {i j : κ} (h : i ≤ j), Function.Injective (step h)
  self : ∀ (i : κ) x, step (le_refl i) x = x
  comp : ∀ {i j k : κ} (h : i ≤ j) (l : j ≤ k), (step l).comp (step h) = step (h.trans l)

variable (E : BooleanChain B)

structure ChainNode (E : BooleanChain B) where
  stage : κ
  val : B stage
  pos : val ≠ ⊥

theorem BooleanChain.step_step {i j k : κ} (h : i ≤ j) (l : j ≤ k) (x : B i) :
    E.step l (E.step h x) = E.step (h.trans l) x :=
  DFunLike.congr_fun (E.comp h l) x

theorem BooleanChain.step_ne {i j : κ} (h : i ≤ j) {x : B i} (n : x ≠ ⊥) :
    E.step h x ≠ ⊥ :=
  fun eq => n (E.inj h (eq.trans (BotHomClass.map_bot _).symm))

theorem BooleanChain.down_step {i j k : κ} (h : i ≤ j) (l : j ≤ k) (x : B j) :
    project (E.step (h.trans l)) (E.step l x) = project (E.step h) x := by
  rw [← E.comp h l,project_comp,project_map _ (E.inj l)]

instance : Preorder (ChainNode E) where
  le p q := ∃ h : q.stage ≤ p.stage, p.val ≤ E.step h q.val
  le_refl p := ⟨le_rfl,(E.self _ _).ge⟩
  le_trans := by
    rintro p q r ⟨u,a⟩ ⟨v,b⟩
    exact ⟨v.trans u,a.trans ((OrderHomClass.mono (E.step u) b).trans_eq (E.step_step v u _))⟩

abbrev BooleanChain.limit := Completion (ChainNode E)

variable [IsDirectedOrder κ]

theorem BooleanChain.common {i j k m : κ} (h : i ≤ k) (l : j ≤ k)
    (h' : i ≤ m) (l' : j ≤ m) (x : B j) :
    project (E.step h) (E.step l x) = project (E.step h') (E.step l' x) := by
  obtain ⟨z,s,t⟩ := exists_ge_ge k m
  rw [← E.down_step h s,← E.down_step h' t,E.step_step,E.step_step]

def BooleanChain.lower (i : κ) (p : ChainNode E) :=
  let t := exists_ge_ge i p.stage
  project (E.step t.choose_spec.1) (E.step t.choose_spec.2 p.val)

theorem BooleanChain.lower_eq {i k : κ} (p : ChainNode E) (h : i ≤ k) (l : p.stage ≤ k) :
    E.lower i p = project (E.step h) (E.step l p.val) :=
  E.common _ _ h l _

theorem BooleanChain.lower_at {i : κ} (p : ChainNode E) (h : i ≤ p.stage) :
    E.lower i p = project (E.step h) p.val := by
  rw [E.lower_eq p h le_rfl,E.self]

theorem BooleanChain.lower_up {i : κ} (p : ChainNode E) (l : p.stage ≤ i) :
    E.lower i p = E.step l p.val := by
  rw [E.lower_eq p le_rfl l]
  exact (congrArg (project (E.step (le_refl i))) (E.self i (E.step l p.val)).symm).trans
    (project_map _ (E.inj (le_refl i)) _)

theorem BooleanChain.lower_ne (i : κ) (p : ChainNode E) : E.lower i p ≠ ⊥ := by
  obtain ⟨z,h,l⟩ := exists_ge_ge i p.stage
  rw [E.lower_eq p h l]
  intro e
  apply E.step_ne l p.pos
  apply bot_unique
  exact ((project_le (E.step h)).mp e.le).trans_eq (BotHomClass.map_bot _)

def BooleanChain.lowerPos (i : κ) (p : ChainNode E) : Positive (B i) :=
  ⟨_,E.lower_ne i p⟩

theorem BooleanChain.lift_condition {i : κ} (p : ChainNode E) (t : Positive (B i))
    (le : t.val ≤ E.lower i p) :
    ∃ q ≤ p, q.stage ≥ i ∧ E.lower i q ≤ t.val := by
  obtain ⟨z,h,l⟩ := exists_ge_ge i p.stage
  rw [E.lower_eq p h l] at le
  have n : E.step h t.val ⊓ E.step l p.val ≠ ⊥ := by
    rw [ne_eq,← project_inf_eq_bot,inf_eq_left.mpr le]
    exact t.property
  let q : ChainNode E := ⟨z,_,n⟩
  exact ⟨q,⟨l,inf_le_right⟩,h,(E.lower_at q h).le.trans ((project_le _).mpr inf_le_left)⟩

theorem BooleanChain.lower_projection (i : κ) : IsProjection (E.lowerPos i) where
  mono := by
    rintro p q ⟨u,a⟩
    obtain ⟨z,h,l⟩ := exists_ge_ge i p.stage
    change E.lower i p ≤ E.lower i q
    rw [E.lower_eq p h l,E.lower_eq q h (u.trans l),← E.step_step u l]
    exact (Relative.proj_gc _).monotone_l (OrderHomClass.mono _ a)
  dense t := by
    let p : ChainNode E := ⟨i,t.val,t.property⟩
    exact ⟨p,(E.lower_up p (le_refl i)).le.trans (E.self i _).le⟩
  lift p t le := by
    obtain ⟨q,l,_,h⟩ := E.lift_condition p t le
    exact ⟨q,l,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
