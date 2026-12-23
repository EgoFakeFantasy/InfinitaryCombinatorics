import Formalizations.UniversalNull.SamplerState
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Extension through a directed union of complete Boolean stages.
The final state is finitely additive. No countable continuity of an
early state or density of the random extension is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open Filter
open scoped ENNReal Topology

variable {A : Type*} [BooleanAlgebra A]

def Charge (p : A → ℝ≥0∞) : Prop :=
  p ⊥ = 0 ∧ p ⊤ = 1 ∧ ∀ x y, x ⊓ y = ⊥ → p (x ⊔ y) = p x + p y

theorem Charge.mono {p : A → ℝ≥0∞} (h : Charge p) : Monotone p := by
  intro x y le
  have d : x ⊓ (y ⊓ xᶜ) = ⊥ := by rw [inf_left_comm]; simp
  have e := h.2.2 _ _ d
  rw [sup_inf_left,sup_eq_right.mpr le,sup_compl_eq_top,inf_top_eq] at e
  exact le_self_add.trans e.ge

theorem Charge.pull {B : Type*} [BooleanAlgebra B] {p : B → ℝ≥0∞} (h : Charge p)
    (f : BoundedLatticeHom A B) : Charge (p ∘ f) := by
  refine ⟨by simp [h.1],by simp [h.2.1],?_⟩
  intro x y e
  have eq : f x ⊓ f y = ⊥ := (f.map_inf' x y).symm.trans ((congrArg f e).trans (map_bot f))
  exact (congrArg p (show f (x ⊔ y) = f x ⊔ f y from f.map_sup' x y)).trans (h.2.2 _ _ eq)

theorem retract {B : Type*} [CompleteBooleanAlgebra B]
    (f : BoundedLatticeHom B A) (hf : Function.Injective f) :
    ∃ s : BoundedLatticeHom A B, ∀ x, s (f x) = x := by
  obtain ⟨s,h⟩ := extend_demands f id ⟨⊤,rfl⟩
    (fun x hx => hf (hx.trans (map_bot f).symm))
    (fun i j => ⟨i ⊓ j,(map_inf f i j).le,le_rfl⟩)
  refine ⟨s,fun x => le_antisymm ?_ (h x)⟩
  have a : xᶜ ≤ s (f xᶜ) := h _
  rw [map_compl',map_compl'] at a
  exact compl_le_compl_iff_le.mp a

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {C : ι → Type*} [∀ i, CompleteBooleanAlgebra (C i)]

theorem charge_limit (f : ∀ i, BoundedLatticeHom (C i) A)
    (hf : ∀ i, Function.Injective (f i))
    (p : ∀ i, C i → ℝ≥0∞) (hp : ∀ i, Charge (p i))
    (agree : ∀ i j, i ≤ j → ∀ x, ∃ y, f j y = f i x ∧ p j y = p i x) :
    ∃ q : A → ℝ≥0∞, Charge q ∧ ∀ i x, q (f i x) = p i x := by
  choose s hs using fun i => retract (f i) (hf i)
  let v (i : ι) := p i ∘ s i
  have hv (i) : Charge (v i) := (hp i).pull (s i)
  let F := Ultrafilter.of (atTop : Filter ι)
  let q (x : A) := (F.map fun i => v i x).lim
  have conv (x) : Tendsto (fun i => v i x) (F : Filter ι) (𝓝 (q x)) :=
    Ultrafilter.le_nhds_lim _
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique (conv _) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hv i).1.symm))
  · exact tendsto_nhds_unique (conv _) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hv i).2.1.symm))
  · intro x y dis
    exact tendsto_nhds_unique (conv _) (((conv x).add (conv y)).congr'
      (Eventually.of_forall fun i => ((hv i).2.2 x y dis).symm))
  intro i x
  apply tendsto_nhds_unique (conv _)
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ j in (F : Filter ι), i ≤ j from Ultrafilter.of_le _ (eventually_ge_atTop i)]
    with j e
  obtain ⟨y,h,k⟩ := agree i j e x
  change p i x = p j (s j (f i x))
  rw [← h,hs,k]

theorem strict_limit (f : ∀ i, BoundedLatticeHom (C i) A)
    (hf : ∀ i, Function.Injective (f i))
    (p : ∀ i, C i → ℝ≥0∞) (hp : ∀ i, Charge (p i))
    (agree : ∀ i j, i ≤ j → ∀ x, ∃ y, f j y = f i x ∧ p j y = p i x)
    (cover : ∀ a : A, a ≠ ⊥ → ∃ i x, f i x ≤ a ∧ 0 < p i x) :
    ∃ q : A → ℝ≥0∞, Charge q ∧ (∀ i x, q (f i x) = p i x) ∧ ∀ a, a ≠ ⊥ → 0 < q a := by
  obtain ⟨q,hq,eq⟩ := charge_limit f hf p hp agree
  refine ⟨q,hq,eq,fun a ha => ?_⟩
  obtain ⟨i,x,le,gt⟩ := cover a ha
  exact gt.trans_le ((eq i x).ge.trans (hq.mono le))

theorem mix {J : Type*} (w : J → ℝ≥0∞) (hw : ∑' j, w j = 1)
    (p : J → A → ℝ≥0∞) (hp : ∀ i, Charge (p i)) :
    Charge (fun a => ∑' j, w j * p j a) := by
  have z (i) := (hp i).1
  have u (i) := (hp i).2.1
  refine ⟨by simp [z],by simp [u,hw],?_⟩
  intro x y dis
  have e (i) := (hp i).2.2 x y dis
  simp_rw [e,mul_add,tsum_add]

theorem mix_positive {J : Type*} (w : J → ℝ≥0∞) (hw : ∀ j, 0 < w j)
    (p : J → A → ℝ≥0∞) (x : A) :
    0 < ∑' j, w j * p j x ↔ ∃ j, 0 < p j x := by
  constructor
  · intro h
    by_contra! no
    have e (j) := le_antisymm (no j) zero_le
    simp [e] at h
  rintro ⟨j,h⟩
  exact (ENNReal.mul_pos_iff.mpr ⟨hw j,h⟩).trans_le (le_tsum (fun j => w j * p j x) j)

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
