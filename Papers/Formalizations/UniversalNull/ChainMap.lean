import Formalizations.UniversalNull.ChainCompletion

/-! The limit of correct squares. The vertical complete embedding and
both projection identities are constructed from the old squares. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [Preorder κ] {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]

structure ChainMap (E : BooleanChain B) (F : BooleanChain C) where
  atStage : ∀ i, CompleteLatticeHom (B i) (C i)
  inj : ∀ i, Function.Injective (atStage i)
  comm : ∀ {i j} (h : i ≤ j) x, F.step h (atStage i x) = atStage j (E.step h x)
  correct : ∀ {i j} (h : i ≤ j) z,
    project (atStage j) (F.step h z) = E.step h (project (atStage i) z)

variable {E : BooleanChain B} {F : BooleanChain C} (d : ChainMap E F)

theorem ChainMap.project_ne (i : κ) {v : C i} (n : v ≠ ⊥) :
    project (d.atStage i) v ≠ ⊥ := by
  intro e
  exact n (bot_unique (((project_le _).mp e.le).trans_eq (BotHomClass.map_bot _)))

def ChainMap.downNode (p : ChainNode F) : ChainNode E :=
  ⟨p.stage,project (d.atStage p.stage) p.val,d.project_ne _ p.pos⟩

theorem ChainMap.down_projection : IsProjection d.downNode where
  mono := by
    rintro p q ⟨h,l⟩
    exact ⟨h,((Relative.proj_gc (d.atStage p.stage)).monotone_l l).trans_eq (d.correct h _)⟩
  dense p := by
    have n : d.atStage p.stage p.val ≠ ⊥ := fun e =>
      p.pos (d.inj p.stage (e.trans (BotHomClass.map_bot _).symm))
    exact ⟨⟨p.stage,_,n⟩,le_rfl,
      (project_map _ (d.inj p.stage) p.val).le.trans (E.self _ _).ge⟩
  lift p t l := by
    obtain ⟨h',a⟩ := l
    have h : p.stage ≤ t.stage := h'
    change t.val ≤ E.step h (project (d.atStage p.stage) p.val) at a
    rw [← d.correct h] at a
    have n : d.atStage t.stage t.val ⊓ F.step h p.val ≠ ⊥ := by
      rw [ne_eq,← project_inf_eq_bot,inf_eq_left.mpr a]
      exact t.pos
    refine ⟨⟨t.stage,_,n⟩,⟨h,inf_le_right⟩,le_rfl,?_⟩
    exact ((project_le (d.atStage t.stage)).mpr inf_le_left).trans (E.self _ _).ge

def ChainMap.induced : CompleteLatticeHom E.limit F.limit := d.down_projection.embed

theorem ChainMap.induced_inj : Function.Injective d.induced := d.down_projection.injective

variable [IsDirectedOrder κ]

theorem ChainMap.induced_old (i : κ) (x : B i) :
    d.induced (E.into i x) = F.into i (d.atStage i x) := by
  apply completion_ext
  intro p
  obtain ⟨k,h,l⟩ := exists_ge_ge i p.stage
  rw [induced,d.down_projection.cone_embed,← project_le,← project_le,
    E.project_into,F.project_into,E.lower_eq (d.downNode p) h l,F.lower_eq p h l]
  change project (E.step h) (E.step l (project (d.atStage p.stage) p.val)) ≤ x ↔ _
  rw [project_le,project_le,← d.correct l,project_le,d.comm]

theorem ChainMap.induced_project (i : κ) (z : C i) :
    project d.induced (F.into i z) = E.into i (project (d.atStage i) z) := by
  by_cases n : z = ⊥
  · rw [n,BotHomClass.map_bot,(Relative.proj_gc _).l_bot,(Relative.proj_gc _).l_bot,
      BotHomClass.map_bot]
  let p : ChainNode F := ⟨i,z,n⟩
  change project d.induced (F.into p.stage p.val) =
    E.into (d.downNode p).stage (d.downNode p).val
  rw [F.into_cone,E.into_cone]
  exact d.down_projection.project_cone _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
