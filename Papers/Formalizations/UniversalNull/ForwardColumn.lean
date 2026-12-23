import Formalizations.UniversalNull.SliceHit
import Formalizations.UniversalNull.PairOrbit

/-! Read a positive table slot in the single chosen column. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u

variable {T : Type u} [CompleteBooleanAlgebra T] [Nontrivial T]
    (f : CompleteLatticeHom T (OneColumn T)) (pr : project f = projection)
    {ι : Type*} [Fintype ι]

include pr in
theorem one_pin (i : ι) (t : T) (ht : t ≠ ⊥) :
    ∃ p : Mounted (Point T) ι, (p.2.val i).val ⊆ traceSet t ∧
      (∀ j, j ≠ i → (p.2.val j).val = univ) ∧ f t ≤ cone (pick i p) := by
  classical
  let L (j : ι) : Label (Point T) := if j = i then stoneLabel t else ⟨univ,isClopen_univ⟩
  have good (j : ι) : (L j).val.Nonempty := by
    by_cases h : j = i
    · rw [show L j = stoneLabel t from by simp [L,h]]
      exact point_of_pos ht
    simp [L,h]
  let p : Mounted (Point T) ι :=
    (⟨univ,isOpen_univ,⟨⟨fun _ => Classical.arbitrary (Point T)⟩,trivial⟩⟩,⟨L,good⟩)
  have li : L i = stoneLabel t := by simp [L]
  refine ⟨p,show (L i).val ⊆ traceSet t from by rw [li]; exact Subset.rfl,
    fun j h => show (L j).val = univ from by simp [L,h],?_⟩
  have eq : (pick i p).val.2 = t := by
    change labelVal (L i) = t
    rw [li]
    exact (stoneIso T).symm_apply_apply _
  exact (congrArg f eq).ge.trans (column_bound f pr (pick i p) rfl)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    {mass : T → ℝ≥0∞} (charge : Charge mass) (pos : ∀ t, t ≠ ⊥ → 0 < mass t)

abbrev TableIndex := Σ n : ℕ, {c : Fin n → Cell // Apart c} × Fin n

include pr charge pos in
theorem integrate_slot {c : ι → Cell} {s : Installed (Point T) (law b a) c}
    (S : SlotState b a s) (i : ι) :
    ∃ q : Point (OneColumn T) → Full b a (Point T) Unit → ℝ≥0∞, (∀ y, Charge (q y)) ∧
      (∀ t : T, t ≠ ⊥ → ∀ y : Point (OneColumn T), y (f t) →
        q y (sampleVal b a (fun _ : Unit => stoneLabel t)) = 1) ∧
      ∀ (p : Mounted (Point T) ι) (v : Full b a (Point T) Unit) (d : ℝ≥0∞), 0 < d →
        (∀ x : TablePoint (Point T) ι, x (cone p) → d ≤ S.v i x v) →
        ∃ r, 0 < r ∧ ∀ y : Point (OneColumn T), y (cone (pick i p)) → r ≤ q y v := by
  obtain ⟨q,hq,full,lb⟩ := down_column charge pos i (S.v i) (S.charge i)
  refine ⟨q,hq,fun t ht y hy => ?_,lb⟩
  obtain ⟨p,le,top,bound⟩ := one_pin f pr i t ht
  exact full p _ top (S.pin i p (stoneLabel t) le) y (point_mono y bound hy)


variable (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
include pr charge pos hb ha in
theorem forward_columns :
    ∃ q : TableIndex → Point (OneColumn T) → Full b a (Point T) Unit → ℝ≥0∞,
      (∀ i y, Charge (q i y)) ∧
      (∀ i (t : T), t ≠ ⊥ → ∀ y : Point (OneColumn T), y (f t) →
        q i y (sampleVal b a (fun _ : Unit => stoneLabel t)) = 1) ∧
      ∀ v : Full b a (Point T) Unit, v ≠ ⊥ →
        ∃ (i : TableIndex) (c : OneColumn T) (r : ℝ≥0∞), c ≠ ⊥ ∧ 0 < r ∧
          ∀ y : Point (OneColumn T), y c → r ≤ q i y v := by
  let F := fun n (c : Fin n → Cell) (h : Apart c) =>
    Classical.choice (installed (Z := Point T) b a hb ha c h)
  let S := fun n c h => Classical.choice (slot_state b a hb ha (F n c h))
  choose q hq pin lb using fun i : TableIndex =>
    integrate_slot f pr b a charge pos (S i.1 i.2.1.val i.2.1.property) i.2.2
  refine ⟨q,hq,pin,fun v ne => ?_⟩
  obtain ⟨n,c,h,i,p,d,hd,high⟩ := slots_hit b a hb F S v ne
  let k : TableIndex := ⟨n,⟨c,h⟩,i⟩
  obtain ⟨r,hr,yes⟩ := lb k p v d hd high
  exact ⟨k,_,r,cone_pos (pick i p),hr,yes⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
