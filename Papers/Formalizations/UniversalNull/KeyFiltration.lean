import Formalizations.UniversalNull.ForestCategory

/-! The actual key space of the forest. At level zero all keys are
separated. Subsequent levels reveal one further bit on each key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.KeyFiltration

open MeasureTheory MeasurableSpace Filter Set DiagonalDensity

abbrev Input := ℕ × (ℕ → Bool)
abbrev Cell := Σ n : ℕ, ℕ × (Fin n → Bool)

def code (n : ℕ) (x : Input) : ℕ × (Fin n → Bool) := (x.1, fun i => x.2 i)
def cyl (c : Cell) : Set Input := {x | code c.1 x = c.2}
def slot (n : ℕ) (x : Input) : Cell := ⟨n, code n x⟩

theorem truncate {n k : ℕ} (h : n ≤ k) {x y : Input}
    (eq : code k x = code k y) : code n x = code n y := by
  apply Prod.ext
  · have key := congrArg Prod.fst eq
    exact key
  funext i
  exact congrFun (congrArg Prod.snd eq) (Fin.castLE h i)

theorem cyl_measurable (c : Cell) : MeasurableSet (cyl c) := by
  have hm : Measurable (code c.1) := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp measurable_snd)
  exact hm (measurableSet_singleton c.2)

@[instance_reducible] def level (n : ℕ) : MeasurableSpace Input where
  MeasurableSet' A := MeasurableSet A ∧ ∀ x y, code n x = code n y → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl, fun x y eq => not_congr (h.2 x y eq)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion fun i => (h i).1, fun x y eq => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 x y eq

def levels : Filtration ℕ (inferInstance : MeasurableSpace Input) where
  seq := level
  mono' := fun _ _ h _ hs => ⟨hs.1, fun x y eq => hs.2 x y (truncate h eq)⟩
  le' := fun _ _ hs => hs.1

private theorem read_keys {α : Type*} [MeasurableSpace α] {f : α → Input}
    (key : Measurable (fun a => (f a).1)) (bit : ∀ i, Measurable (fun a => (f a).2 i)) :
    Measurable f :=
  key.prodMk (measurable_pi_iff.mpr bit)

theorem generates : (⨆ n, levels n) = (inferInstance : MeasurableSpace Input) := by
  refine le_antisymm (iSup_le levels.le) ?_
  have key : @Measurable Input ℕ (⨆ n, levels n) _ Prod.fst := by
    intro U hu
    apply (le_iSup levels.seq 0)
    refine ⟨measurable_fst hu, fun x y eq => ?_⟩
    change x.1 ∈ U ↔ y.1 ∈ U
    have e := congrArg Prod.fst eq
    rw [show x.1 = y.1 from e]
  have bit (i : ℕ) : @Measurable Input Bool (⨆ n, levels n) _ (fun x => x.2 i) := by
    intro U hu
    apply (le_iSup levels.seq (i+1))
    refine ⟨((measurable_pi_apply i).comp measurable_snd) hu, fun x y eq => ?_⟩
    change x.2 i ∈ U ↔ y.2 i ∈ U
    rw [show x.2 i = y.2 i from congrFun (congrArg Prod.snd eq) ⟨i, Nat.lt_succ_self i⟩]
  exact fun _ h => (@read_keys Input (⨆ n, levels n) id key bit) h

theorem slot_measurable (n : ℕ) (x : Input) :
    MeasurableSet[levels n] (cyl (slot n x)) := by
  refine ⟨cyl_measurable _, fun y z eq => ?_⟩
  change code n y = code n x ↔ code n z = code n x
  rw [eq]

theorem slot_atom (n : ℕ) (x : Input) (U : Set Input)
    (hu : MeasurableSet[levels n] U) (hx : x ∈ U) : cyl (slot n x) ⊆ U :=
  fun y hy => (hu.2 y x hy).mpr hx

theorem slot_basis (c : Cell) (x : Input) (h : x ∈ cyl c) :
    ∀ᶠ n in atTop, cyl (slot n x) ⊆ cyl c := by
  filter_upwards [eventually_ge_atTop c.1] with n hn
  intro y hy
  exact (truncate hn (show code n y = code n x from hy)).trans h

variable {X τ G : Type*} [TopologicalSpace X] [BaireSpace X]
  [MeasurableSpace X] [BorelSpace X] [Group G] [Countable G] [MulAction G X]
  [MulAction G Input]

/-- Only geometry and the law of the moves remain as inputs. The base
is evaluated up to meagre sets, the random fibre up to null sets. -/
theorem fixed_one (ν : Measure Input) [IsProbabilityMeasure ν]
    (pos : ∀ c, 0 < ν.real (cyl c))
    (A : τ → Cell → Set X) (labels : ∀ t c, IsOpen (A t c))
    (P : Set (Set X)) (op : ∀ q ∈ P, IsOpen q)
    (dense : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ q ∈ P, q ⊆ U)
    (ct : ∀ g : G, Continuous (fun x : X => g • x))
    (ot : ∀ g : G, IsOpenMap (fun x : X => g • x))
    (my : ∀ g : G, Measurable (fun y : Input => g • y))
    (ny : ∀ g : G, Tendsto (fun y : Input => g • y) (ae ν) (ae ν))
    (move : Relocation ν cyl A (fun (g : G) x => g • x) (fun g y => g • y))
    (place : ∀ c, BasicPlacement P cyl A (fun (g : G) x => g • x) (fun g y => g • y) (cyl c))
    (refineLabel : ∀ t c d, cyl d ⊆ cyl c → A t c ⊆ A t d)
    (pieces : ∀ (g : G) c, ∀ y ∈ cyl c, ∃ b d, y ∈ cyl b ∧ cyl b ⊆ cyl c ∧
      g • y ∈ cyl d ∧ ∀ t x, x ∈ A t b → g • x ∈ A t d)
    {E : Set (X × Input)} (hE : MeasurableSet E) :
    (∀ g : G, ∀ᶠ x in residual X, ∀ᵐ y ∂ν, (g • x,g • y) ∈ E ↔ (x,y) ∈ E) ↔
    Generated (residual X) ν cyl A E :=
  single_input cyl_measurable pos (fun t c => (labels t c).measurableSet) hE
    (fun g => (ct g).measurable) my
    (fun g => tendsto_residual_of_isOpenMap (ct g) (ot g)) ny move
    (fun c => placement_of_basis op dense labels ct ot (place c))
    refineLabel pieces levels generates slot slot_measurable (fun _ _ => rfl) slot_atom slot_basis

end InfinitaryCombinatorics.Formalizations.UniversalNull.KeyFiltration
