import Formalizations.UniversalNull.MountedPoints

/-! Two independent copies force unequal reals only if no
positive condition decides the whole sequence. The forward implication
gives a dense set of two-row tests for a single bit of disagreement. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

variable {T : Type u} [CompleteBooleanAlgebra T] (x : ℕ → T)

def splitsReal : Prop :=
  ∀ t : T, t ≠ ⊥ → ∃ n, ¬ t ≤ x n ∧ ¬ t ≤ (x n)ᶜ

variable {H : Type u} [CompleteBooleanAlgebra H]

def equalReal (l r : CompleteLatticeHom T H) : H :=
  ⨅ n, (l (x n) ⊓ r (x n)) ⊔ (l ((x n)ᶜ) ⊓ r ((x n)ᶜ))

theorem forced_split (l r : CompleteLatticeHom T H)
    (ind : ∀ t : T, t ≠ ⊥ → l t ⊓ r t ≠ ⊥)
    (diff : equalReal x l r = ⊥) : splitsReal x := by
  classical
  intro t ht
  by_contra no
  apply ind t ht
  apply bot_unique
  rw [← diff]
  apply le_iInf
  intro n
  by_cases h : t ≤ x n
  · exact le_sup_of_le_left (inf_le_inf (OrderHomClass.mono l h) (OrderHomClass.mono r h))
  have k : t ≤ (x n)ᶜ := by
    by_contra u
    exact no ⟨n,h,u⟩
  exact le_sup_of_le_right (inf_le_inf (OrderHomClass.mono l k) (OrderHomClass.mono r k))

def disagreeTest : Set (Bool → Label (Point T)) :=
  {u | ∃ n, ∀ z ∈ (u false).val, ∀ w ∈ (u true).val, ¬ (z (x n) ↔ w (x n))}

theorem split_dense (s : splitsReal x) : ProductDense (disagreeTest x) := by
  classical
  intro u hu
  obtain ⟨z,_⟩ := hu false
  have ntop : (⊤ : T) ≠ ⊥ := by
    intro e
    have eq := congrArg z e
    simp at eq
  letI : Nontrivial T := ⟨⊤,⊥,ntop⟩
  let t := labelVal (u false)
  let v := labelVal (u true)
  obtain ⟨n,h,k⟩ := s t (label_ne _ (hu false))
  have nt : (u false).val = traceSet t := (label_read _).symm
  have nv : (u true).val = traceSet v := (label_read _).symm
  have make (p q : T) (np : p ≠ ⊥) (nq : q ≠ ⊥) (pt : p ≤ t) (qv : q ≤ v)
      (dis : ∀ z : Point T, z p → ∀ w : Point T, w q → ¬ (z (x n) ↔ w (x n))) :
      ∃ w ∈ disagreeTest x, ∀ i, (w i).val.Nonempty ∧ (w i).val ⊆ (u i).val := by
    refine ⟨(fun i => if i then stoneIso T q else stoneIso T p),⟨n,dis⟩,?_⟩
    intro i
    cases i
    · rw [nt]
      exact ⟨point_of_pos np,(trace_le _ _).mpr pt⟩
    rw [nv]
    exact ⟨point_of_pos nq,(trace_le _ _).mpr qv⟩
  by_cases a : v ≤ x n
  · refine make (t ⊓ (x n)ᶜ) v
      (fun z => h (disjoint_compl_right_iff.mp (disjoint_iff.mpr z)))
      (label_ne _ (hu true)) inf_le_left le_rfl ?_
    intro z hz w hw eq
    rw [InfHomClass.map_inf,map_compl'] at hz
    exact hz.2 (eq.mpr ((trace_le _ _).mpr a hw))
  refine make (t ⊓ x n) (v ⊓ (x n)ᶜ)
    (fun z => k (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr z)))
    (fun z => a (disjoint_compl_right_iff.mp (disjoint_iff.mpr z)))
    inf_le_left inf_le_left ?_
  intro z hz w hw eq
  rw [InfHomClass.map_inf] at hz
  rw [InfHomClass.map_inf,map_compl'] at hw
  exact hw.2 (eq.mp hz.2)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
