import Formalizations.UniversalNull.FlattenAction
import Formalizations.UniversalNull.CompressionTransfer

/-! Local fixed density and compression pass through the same
equivariant isomorphisms that identify the random extensions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {C : κ → Type u} [∀ i, CompleteBooleanAlgebra (C i)]
    {M : Type u} [CompleteBooleanAlgebra M] {H : Subgroup Move}
    {Γ Ω Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Ω] [MeasurableSpace Δ]
    [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ]
    {γ : Measure Γ} {μ : Measure Ω} {δ : Measure Δ}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] [IsProbabilityMeasure δ]

theorem Stages.DenseAt.transfer {F : Stages B A} {G : Stages C M} {x : A} {y : M}
    (d : F.DenseAt H x) (e : A ≃o M) (eq : e x = y)
    (comm : ∀ g v, e (F.act.map g v) = G.act.map g (e v))
    (send : ∀ z, F.Old z → G.Old (e z)) : G.DenseAt H y := by
  intro p np le inv
  obtain ⟨v,rfl⟩ := e.surjective p
  have n : v ≠ ⊥ := fun h => np (by rw [h,BotHomClass.map_bot])
  have hv : Invariant F.act H v := fun g h => e.injective ((comm g v).trans (inv g h))
  obtain ⟨q,old,nq,l⟩ := d v n (e.le_iff_le.mp (le.trans_eq eq.symm)) hv
  exact ⟨e q,send q old,fun h => nq (e.injective (h.trans (BotHomClass.map_bot e).symm)),
    e.monotone l⟩

theorem Compresses.transfer {α : Dynamics A} {β : Dynamics M} {ρ : Measure Input}
    [IsProbabilityMeasure ρ] (h : Compresses ρ α) (e : A ≃o M)
    (comm : ∀ g p, e (α.map g p) = β.map g (e p)) : Compresses ρ β := by
  refine compression_limit ρ (B := fun _ : Unit => A) (fun _ => α) β
    (fun _ => CompleteLatticeHom.OrderIso.toCompleteLatticeHom e)
    (fun _ => e.injective) (fun _ => comm) ?_ (fun _ => h)
  intro p ne
  obtain ⟨q,rfl⟩ := e.surjective p
  exact ⟨(),q,fun k => ne (by rw [k,BotHomClass.map_bot]),le_rfl⟩

variable (F : Stages B A)

theorem flatten_old (s : Motion Move Γ γ) (t : Motion Move Ω μ)
    (z : Extension μ (Extension γ A)) (old : ((F.append s).append t).Old z) :
    (F.append (s.pair t)).Old (flatten γ μ A z) := by
  obtain ⟨j,a,_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩ := old
  refine ⟨j,flatten γ μ _ a,_,⟨w,hw,rfl⟩,?_⟩
  change flatten γ μ A (rebase μ (rebase γ (F.emb j)) a ⊓
    extend μ _ (extend γ _ w)) = rebase _ (F.emb j) _ ⊓ _
  rw [InfHomClass.map_inf,flatten_natural,flatten_base]

theorem rename_old {e : Δ ≃ᵐ Γ} (π : MeasurePreserving e δ γ)
    (s : Motion Move Γ γ) (t : Motion Move Δ δ)
    (z : Extension γ A) (old : (F.append s).Old z) :
    (F.append t).Old (renameInput π A z) := by
  obtain ⟨j,a,_,⟨w,hw,rfl⟩,rfl⟩ := old
  refine ⟨j,renameInput π _ a,_,⟨w,hw,rfl⟩,?_⟩
  change renameInput π A (rebase γ (F.emb j) a ⊓ extend γ _ w) = rebase _ (F.emb j) _ ⊓ _
  rw [InfHomClass.map_inf,rename_natural,rename_base]

theorem unique_extend [Subsingleton Γ] [Nonempty Γ] :
    ∃ e : A ≃o Extension γ A, ∀ a, e a = extend γ A a := by
  let f := extend γ A
  have onto : Function.Surjective f := by
    intro p
    obtain ⟨E,m,eq⟩ := event_rep _ (present γ A p)
    obtain ⟨y⟩ := ‹Nonempty Γ›
    have mt : MeasurableSet {x : Point A | (x,y) ∈ E} := (measurable_id.prodMk measurable_const) m
    obtain ⟨a,e⟩ := trace_rep _ mt
    refine ⟨a,(present γ A).injective ?_⟩
    rw [← eq]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    apply eventually_curry_iff.mpr
    filter_upwards [e] with x hx
    exact Eventually.of_forall fun z => by
      change x a = ((x,z) ∈ E)
      rw [Subsingleton.elim z y]
      exact propext hx
  let i : A ↪o Extension γ A := ⟨⟨f,extend_inj γ⟩,by
    intro x y
    change f x ≤ f y ↔ x ≤ y
    rw [← inf_eq_left,← InfHomClass.map_inf,(show Function.Injective f from extend_inj γ).eq_iff,
      inf_eq_left]⟩
  exact ⟨OrderIso.ofSurjective i onto,fun _ => rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
