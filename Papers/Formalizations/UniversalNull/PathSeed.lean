import Formalizations.UniversalNull.PathConstant
import Formalizations.UniversalNull.SamplerSize

/-! The absolute end of each path is represented by the two-element
algebra in the universe of the diagram. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

abbrev Seed := Set (ULift.{u} Unit)

theorem seed_cases (x : Seed) : x = ⊥ ∨ x = ⊤ := by
  rcases Set.eq_empty_or_nonempty x with h|⟨a,h⟩
  · exact Or.inl h
  exact Or.inr (Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ h)

def seed (M : Type u) [CompleteBooleanAlgebra M] : CompleteLatticeHom Seed M := by
  classical
  let f (x : Seed.{u}) : M := if x = ⊥ then ⊥ else ⊤
  have bot : f ⊥ = ⊥ := if_pos rfl
  have top : f ⊤ = ⊤ := if_neg top_ne_bot
  refine { toFun := f, map_sInf' := ?_, map_sSup' := ?_ }
  · intro S
    by_cases h : ⊥ ∈ S
    · rw [bot_unique (sInf_le h),bot,bot_unique (sInf_le (show (⊥ : M) ∈ f '' S from
        ⟨⊥,h,bot⟩))]
    have t (x) (hx : x ∈ S) : x = ⊤ := (seed_cases x).resolve_left (fun e => h (e ▸ hx))
    rw [top_unique (le_sInf (fun x hx => (t x hx).ge)),top]
    exact (top_unique (le_sInf (by rintro _ ⟨x,hx,rfl⟩; rw [t x hx,top]))).symm
  · intro S
    by_cases h : ⊤ ∈ S
    · rw [top_unique (le_sSup h),top,top_unique (le_sSup (show (⊤ : M) ∈ f '' S from
        ⟨⊤,h,top⟩))]
    have t (x) (hx : x ∈ S) : x = ⊥ := (seed_cases x).resolve_right (fun e => h (e ▸ hx))
    rw [bot_unique (sSup_le (fun x hx => (t x hx).le)),bot]
    exact (bot_unique (sSup_le (by rintro _ ⟨x,hx,rfl⟩; rw [t x hx,bot]))).symm

theorem seed_nat (f : CompleteLatticeHom M N) (x : Seed) : f (seed M x) = seed N x := by
  rcases seed_cases x with rfl|rfl <;> simp only [BotHomClass.map_bot,TopHomClass.map_top] <;> simp

theorem Charged.nontrivial (h : Charged M) : Nontrivial M := by
  obtain ⟨p,h,_⟩ := h
  exact ⟨⊥,⊤,fun e => zero_ne_one (h.1.symm.trans ((congrArg p e).trans h.2.1))⟩

theorem Charged.seed_inj (h : Charged M) : Function.Injective (seed M) := by
  letI := h.nontrivial
  intro x y
  rcases seed_cases x with rfl|rfl <;> rcases seed_cases y with rfl|rfl <;> simp only [BotHomClass.map_bot,TopHomClass.map_top] <;> simp

theorem seed_charged : Charged Seed.{u} := by
  let x : Point Seed.{u} := Classical.arbitrary _
  let j := BoundedLatticeHom.id Seed.{u}
  refine ⟨_,(boolean_state_strict j).charge x,fun v n => ?_⟩
  rw [(seed_cases v).resolve_left n,(boolean_state_strict j).charge x |>.2.1]
  exact zero_lt_one

theorem Charged.over_seed (h : Charged M) : Nonempty (Over (seed M)) := by
  obtain ⟨p,h,positive⟩ := h
  refine ⟨⟨fun _ => p,fun _ => h,fun _ => ⟨_,measurable_const,EventuallyEq.rfl⟩,?_⟩⟩
  intro a
  apply Eventually.of_forall
  intro x
  rcases seed_cases (project (seed M) a) with eq|eq
  · have ab : a = ⊥ := bot_unique (((project_le _).mp eq.le).trans_eq (BotHomClass.map_bot _))
    rw [eq,ab,h.1,BotHomClass.map_bot]
    simp
  have ne : a ≠ ⊥ := fun e => top_ne_bot (eq.symm.trans (e ▸ (Relative.proj_gc _).l_bot))
  rw [eq,TopHomClass.map_top]
  simp [positive a ne]

theorem charged_iff : Charged M ↔ Nonempty (Over (seed M)) :=
  ⟨Charged.over_seed,fun ⟨p⟩ => seed_charged.extend p⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
