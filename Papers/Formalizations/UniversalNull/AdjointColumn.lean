import Formalizations.UniversalNull.RandomStateLift

/-! Realize the given Boolean map as a complete embedding, without
having to replace the old event order by a new completion. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    (f : BoundedLatticeHom M A) (r : A → M) (adj : GaloisConnection r f)

def column (adj : GaloisConnection r f) : CompleteLatticeHom M A where
  toFun := f
  map_sInf' _ := adj.u_sInf_eq_sInf_image
  map_sSup' _ := by
    have gc : GaloisConnection f (fun y => (r yᶜ)ᶜ) := by
      intro x y
      change f x ≤ y ↔ x ≤ (r yᶜ)ᶜ
      rw [← compl_le_compl_iff_le,← map_compl',← adj]
      exact le_compl_comm
    exact gc.l_sSup_eq_sSup_image

theorem column_proj (adj : GaloisConnection r f) (a : A) : project (column f r adj) a = r a :=
  le_antisymm ((project_le _).mpr (adj.le_u_l a)) ((adj _ _).mpr (le_map_project (column f r adj) _))

theorem reflects_bot {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    (g : BoundedLatticeHom B C) (zero : ∀ b, g b = ⊥ → b = ⊥) : Function.Injective g := by
  have le (b c : B) (h : g b = g c) : b ≤ c := by
    rw [← disjoint_compl_right_iff,disjoint_iff]
    apply zero
    rw [InfHomClass.map_inf,map_compl',h,inf_compl_eq_bot]
  exact fun b c h => le_antisymm (le b c h) (le c b h.symm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem base_injective (_P : Law μ M) : Function.Injective (base μ M) := by
  apply reflects_bot
  intro a h
  apply bot_unique
  apply (trace_residual_le _ _).mp
  rw [base_eq] at h
  have eq := eventually_curry_iff.mp ((event_le _ (ht := MeasurableSet.empty)).mp h.le)
  filter_upwards [eq] with x hx
  intro ha
  obtain ⟨_,no⟩ := hx.exists
  exact (no ha).elim

theorem lift_injective (P : Law μ M) (Q : Law μ A) {i : CompleteLatticeHom M A}
    {p : Point M → A → ℝ≥0∞} (h : StrictName (project i) p) :
    Function.Injective (lift μ i) := by
  obtain ⟨I⟩ := h.integral
  apply reflects_bot
  intro b hb
  apply (zero_iff P.strict (base μ M) P.adj _).mp
  apply Eventually.of_forall
  intro x
  rw [← mix_pull I Q P h,hb]
  exact (mix_charge I Q x).1

variable (e : A ≃o Rand μ M) (P : Law μ M)

def prefixColumn : CompleteLatticeHom M A := column _ _ (prefix_adj e P)

theorem prefix_injective : Function.Injective (prefixColumn e P) :=
  e.symm.injective.comp (base_injective P)

theorem prefix_project (a : A) : project (prefixColumn e P) a = P.proj (e a) :=
  column_proj _ _ _ a

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
