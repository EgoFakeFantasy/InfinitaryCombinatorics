import InfinitaryCombinatorics.PCF.SpectralIncidence

/-!
# Listing rows with a common cofinal threshold

High labels on a single cofinal tail are evaluated in the original
product. A bound modulo the high threshold removes excessive incidence
at every individual coordinate.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ : Cardinal.{u}}

/-- Thin the incidence of all the high rows simultaneously.
Every high label is assumed absent on each bounded prefix of μ. -/
theorem sparse_cofinal_rows (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hw : #X ≤ μ) (hh : ∀ x, μ < b x) (hb : ∀ x, Possible a (b x))
    (tail : ∀ x θ, θ < μ → ¬ OnSupport a {i | a i ≤ θ} (b x)) :
    ∃ G : X → Set I, (∀ x, Generates a (b x) (G x)) ∧ LightIncidence a G := by
  classical
  obtain ⟨d⟩ : Nonempty (X ↪ Point μ) := hw.trans (mk_ord_toType _).ge
  let γ (x : X) := (Ordinal.ToType.mk.symm (d x)).val
  have small (x : X) : (γ x).card < μ := lt_ord.mp (Ordinal.ToType.mk.symm (d x)).property
  let v (x : X) : Section a := fun i =>
    if h : (γ x).card < a i then Ordinal.ToType.mk ⟨γ x,lt_ord.mpr h⟩
    else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  obtain ⟨g,hg⟩ := progressive_directed hr hp (Order.succ μ) _
    (Order.lt_succ_iff.mpr hw) v
  change Section a at g
  choose A hA using fun x => progressive_generator hr hp (hb x)
  let G (x : X) := {i ∈ A x | (γ x).card < a i ∧ v x i < g i}
  refine ⟨G,?_,?_⟩
  · intro x
    refine generator_of_ultra (S := G x) hr hp ?_ ?_
    · exact (belowIdeal a _).subset_small (hA x).small (fun i (h : i ∈ G x) => h.1)
    intro U hu ht
    have p := ultra_generator hr hp (hA x) hu ht
    have bad : U.Small (· ∈ {i | a i ≤ (γ x).card}) :=
      by_contra fun hn => tail x _ (small x) ⟨U,hu,hn,ht⟩
    have q := positive_threshold a hu ht (Order.succ_le_of_lt (hh x)) _ (hg x)
    intro hs
    apply p
    apply U.subset_small (U.union_small hs (U.union_small bad q))
    intro i h
    refine or_iff_not_imp_right.mpr fun ht' => ⟨h,lt_of_not_ge (fun t => ht' (.inl t)),?_⟩
    have step : v x i ≤ g i ∧ ¬ g i ≤ v x i := by_contra fun t => ht' (.inr t)
    exact lt_of_le_not_ge step.1 step.2
  intro i
  let f (x : {x // i ∈ G x}) : Iio (g i) := ⟨v x.val i,x.property.2.2⟩
  apply (mk_le_of_injective (f := f) _).trans_lt (initial_small (g i))
  intro x y e
  have ev : v x.val i = v y.val i := congrArg Subtype.val e
  unfold v at ev
  rw [dif_pos x.property.2.1,dif_pos y.property.2.1] at ev
  have step := Ordinal.ToType.mk.injective ev
  have gc := congrArg Subtype.val step
  exact Subtype.ext (d.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext gc)))

/-- A light generating family for the listed requirements. Rows may
repeat and may include additional labels. -/
def LightBook (a : I → Cardinal.{u}) (D : Set Cardinal.{u}) : Prop :=
  ∃ (X : Type u) (b : X → Cardinal.{u}) (G : X → Set I),
    D ⊆ range b ∧ (∀ x, Generates a (b x) (G x)) ∧ LightIncidence a G

/-- Combine the lists over a small family of cofinal thresholds. -/
theorem LightBook.of_cover {D : Set Cardinal.{u}} {F : X → Set Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hx : ∀ i, #X < a i) (cover : D ⊆ ⋃ x, F x)
    (books : ∀ x, LightBook a (F x)) : LightBook a D := by
  classical
  choose Y b G hit gen light using books
  let Z := Σ x, Y x
  let l (z : Z) := b z.1 z.2
  let A (z : Z) := G z.1 z.2
  refine ⟨Z,l,A,?_,fun z => gen z.1 z.2,?_⟩
  · intro ν h
    obtain ⟨x,hx⟩ := mem_iUnion.mp (cover h)
    obtain ⟨y,rfl⟩ := hit x hx
    exact ⟨⟨x,y⟩,rfl⟩
  intro i
  let W (x) := {y // i ∈ G x y}
  let f (z : {z // i ∈ A z}) : Σ x, W x := ⟨z.val.1,z.val.2,z.property⟩
  have inj : Function.Injective f := by
    intro s t h
    exact Subtype.ext (congrArg (fun z : Σ x, W x => (⟨z.1,z.2.val⟩ : Z)) h)
  exact (mk_le_of_injective inj).trans_lt
    ((mk_sigma W).trans_lt (sum_lt_of_isRegular (hr i) (hx i) fun x => light x i))

end InfinitaryCombinatorics.PCF
