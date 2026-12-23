import Formalizations.UniversalNull.ForestOutside
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The forward table map uses all available keys. Its range is
exactly the complement of the table and each target key has finitely
many source pieces. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory

theorem pieces_outside {ι : Type*} [Fintype ι] (c : ι → Cell) :
    ∃ d : ℕ → Cell, Apart d ∧ support d = (support c)ᶜ ∧
      ∀ k, {i | (d i).2.1 = k}.Finite := by
  classical
  let n := Finset.univ.sup fun i => (c i).1
  let m := Finset.univ.sup fun i => (c i).2.1
  let J := {p : ℕ × (Fin n → Bool) // Disjoint (cyl ⟨n,p⟩) (support c)}
  let h : ℕ → J := fun k => ⟨(m+1+k,fun _ => false),by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have a : y.1 = m+1+k := key_of_mem hy
    have b : (c i).2.1 ≤ m := Finset.le_sup (f := fun j => (c j).2.1) (Finset.mem_univ i)
    rw [key_of_mem hi] at a
    omega⟩
  have inj : Function.Injective h := by
    intro i j e
    exact Nat.add_left_cancel (show m+1+i = m+1+j from congrArg (fun x : J => x.val.1) e)
  let : Infinite J := Infinite.of_injective _ inj
  obtain ⟨e⟩ : Nonempty (ℕ ≃ J) := nonempty_equiv_of_countable
  let d := fun i => (⟨n,(e i).val⟩ : Cell)
  refine ⟨d,?_,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro y a b
    exact ne (e.injective (Subtype.ext
      ((show KeyFiltration.code n y = (e i).val from a).symm.trans b)))
  · ext y
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact fun a => disjoint_left.mp (e i).property hi a
    intro hy
    have ok : Disjoint (cyl (slot n y)) (support c) := by
      apply disjoint_left.mpr
      intro z hz hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have l : (c i).1 ≤ n := Finset.le_sup (f := fun j => (c j).1) (Finset.mem_univ i)
      apply hy
      exact mem_iUnion.mpr ⟨i,(truncate l
        (show KeyFiltration.code n z = KeyFiltration.code n y from hz)).symm.trans hi⟩
    obtain ⟨i,ei⟩ := e.surjective ⟨_,ok⟩
    exact mem_iUnion.mpr ⟨i,(congrArg Subtype.val ei).symm⟩
  intro k
  apply Set.Finite.of_injOn (f := fun i => (e i).val.2) (t := univ)
    (fun _ _ => mem_univ _) _ (finite_univ)
  intro i hi j hj eq
  have a : (e i).val.1 = k := hi
  have b : (e j).val.1 = k := hj
  exact e.injective (Subtype.ext (Prod.ext (a.trans b.symm) eq))

def rekey (d : ℕ → Cell) (y : Input) := put (d y.1) y.2

theorem rekey_measurable (d : ℕ → Cell) : Measurable (rekey d) :=
  measurable_from_prod_countable_right fun i => measurable_put (d i)

theorem rekey_embedding {d : ℕ → Cell} (dis : Apart d) :
    MeasurableEmbedding (rekey d) := by
  apply (rekey_measurable d).measurableEmbedding
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change put (d i) x = put (d j) y at h
  have e : i = j := by
    by_contra ne
    exact disjoint_left.mp (dis ne) (put_mem _ x) (h.symm ▸ put_mem _ y)
  subst j
  have eq := congrArg (tail (d i)) h
  simp only [tail_put] at eq
  rw [eq]

theorem rekey_range (d : ℕ → Cell) : range (rekey d) = support d := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨z.1,put_mem _ _⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ⟨(i,tail (d i) y),put_tail hi⟩

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
include hb ha

theorem rekey_null (d : ℕ → Cell) {K : Set Input} (hk : MeasurableSet K) :
    law b a (rekey d ⁻¹' K) = 0 ↔ law b a (support d ∩ K) = 0 := by
  have cover : support root = univ := by
    apply eq_univ_of_forall
    exact fun y => mem_iUnion.mpr ⟨y.1,(mem_root _ _).mpr rfl⟩
  have eq : rekey d ⁻¹' K = ⋃ i, cyl (root i) ∩ rekey d ⁻¹' K := by
    rw [← iUnion_inter,show (⋃ i, cyl (root i)) = univ from cover,univ_inter]
  rw [eq,support,iUnion_inter,measure_iUnion_null_iff,measure_iUnion_null_iff]
  apply forall_congr'
  intro i
  have e : ∀ y ∈ cyl (root i), rekey d y = put (d i) (tail (root i) y) := by
    intro y hy
    unfold rekey
    rw [(mem_root _ _).mp hy]
    rfl
  have rel := carry_average b a hb ha (rekey_measurable d) e K hk
  unfold Synchronous.average at rel
  have z := congrArg (fun r : ℝ => r = 0) rel
  simp only [div_eq_zero_iff,(mass_pos b a hb ha (root i)).ne',(mass_pos b a hb ha (d i)).ne',
    or_false] at z
  exact (measureReal_eq_zero_iff).symm.trans ((Iff.of_eq z).trans (measureReal_eq_zero_iff))


theorem table_map {ι : Type*} [Fintype ι] (c : ι → Cell) :
    ∃ d : ℕ → Cell, Apart d ∧ (∀ k, {i | (d i).2.1 = k}.Finite) ∧
      MeasurableEmbedding (rekey d) ∧ range (rekey d) = (support c)ᶜ ∧
      QuasiMeasurePreserving (rekey d) (law b a) (law b a) ∧
      ∀ K, MeasurableSet K → (law b a (rekey d ⁻¹' K) = 0 ↔ law b a ((support c)ᶜ ∩ K) = 0) := by
  obtain ⟨d,hd,eq,fin⟩ := pieces_outside c
  refine ⟨d,hd,fin,rekey_embedding hd,(rekey_range d).trans eq,
    ⟨(rekey_measurable d).aemeasurable,?_⟩,fun K hk => ?_⟩
  · intro S hs
    let H := toMeasurable (law b a) S
    have mh : MeasurableSet H := measurableSet_toMeasurable _ _
    have nh : law b a H = 0 := (measure_toMeasurable _).trans hs
    apply measure_mono_null (subset_toMeasurable (law b a) S)
    rw [Measure.map_apply (rekey_measurable d) mh]
    exact (rekey_null b a hb ha d mh).mpr (measure_mono_null inter_subset_right nh)
  rw [← eq]
  exact rekey_null b a hb ha d hk
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
