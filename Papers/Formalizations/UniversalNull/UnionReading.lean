import Formalizations.UniversalNull.FixedFunctor

/-! Coherent readings on two directed unions determine a unique
order isomorphism of the completions. Compatibility is checked by
taking both arguments to one further stage. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {M : Type u} [CompleteBooleanAlgebra M]
    (i : ∀ j, CompleteLatticeHom (B j) A) (k : ∀ j, CompleteLatticeHom (B j) M)

theorem nested_comparison
    (fi : ∀ j, Function.Injective (i j)) (fk : ∀ j, Function.Injective (k j))
    (older : ∀ j l, j ≤ l → ∀ x, ∃ y, i l y = i j x ∧ k l y = k j x)
    (j l : κ) (x : B j) (y : B l) :
    Disjoint (k j x) (k l y) ↔ Disjoint (i j x) (i l y) := by
  obtain ⟨m,s,t⟩ := exists_ge_ge j l
  obtain ⟨x',a,c⟩ := older _ _ s x
  obtain ⟨y',b,d⟩ := older _ _ t y
  rw [← a,← b,← c,← d,disjoint_iff,disjoint_iff,
    ← InfHomClass.map_inf,← InfHomClass.map_inf]
  exact ⟨fun h => by rw [fk m (h.trans (BotHomClass.map_bot _).symm),BotHomClass.map_bot],
    fun h => by rw [fi m (h.trans (BotHomClass.map_bot _).symm),BotHomClass.map_bot]⟩

theorem union_iso
    (fi : ∀ j, Function.Injective (i j)) (fk : ∀ j, Function.Injective (k j))
    (older : ∀ j l, j ≤ l → ∀ x, ∃ y, i l y = i j x ∧ k l y = k j x)
    (di : ∀ a, a ≠ ⊥ → ∃ j x, i j x ≠ ⊥ ∧ i j x ≤ a)
    (dk : ∀ a, a ≠ ⊥ → ∃ j x, k j x ≠ ⊥ ∧ k j x ≤ a) :
    ∃ e : A ≃o M, ∀ j x, e (i j x) = k j x := by
  let a := fun p : Σ j, B j => i p.1 p.2
  let m := fun p : Σ j, B j => k p.1 p.2
  have sa : ∀ x, spanned a x := by
    apply span_of_dense
    intro x nx
    obtain ⟨j,p,n,l⟩ := di x nx
    exact ⟨⟨j,p⟩,n,l⟩
  have sm : ∀ x, spanned m x := by
    apply span_of_dense
    intro x nx
    obtain ⟨j,p,n,l⟩ := dk x nx
    exact ⟨⟨j,p⟩,n,l⟩
  obtain ⟨e,he,_,r⟩ := fixed_compare a m (fun _ : Unit => OrderIso.refl _)
    sa (fun _ _ => rfl) (fun _ _ => sm _) (fun p q =>
      nested_comparison i k fi fk older _ _ p.2 q.2)
  have onto : Function.Surjective e := fun x => (r x).mpr fun _ => rfl
  exact ⟨OrderIso.ofSurjective e onto,fun j x => he ⟨j,x⟩⟩

omit [Preorder κ] [IsDirectedOrder κ] in
theorem union_ext
    (di : ∀ a, a ≠ ⊥ → ∃ j x, i j x ≠ ⊥ ∧ i j x ≤ a)
    (f g : CompleteLatticeHom A M) (h : ∀ j x, f (i j x) = g (i j x)) : f = g := by
  apply CompleteLatticeHom.ext
  intro a
  have e : a = ⨆ j, ⨆ x, ⨆ (_ : i j x ≤ a), i j x := by
    apply le_antisymm
    · rw [← disjoint_compl_right_iff,disjoint_iff]
      by_contra n
      obtain ⟨j,x,nx,l⟩ := di _ n
      apply nx
      apply bot_unique
      refine (le_inf ?_ (l.trans inf_le_right)).trans inf_compl_eq_bot.le
      exact le_iSup_of_le j (le_iSup₂_of_le x (l.trans inf_le_left) le_rfl)
    exact iSup_le fun _ => iSup₂_le fun _ l => l
  rw [e]
  simp only [_root_.map_iSup,h]

variable {T : κ → Type u} [∀ j, CompleteBooleanAlgebra (T j)]
    (r : ∀ j, CompleteLatticeHom (T j) M) (u : ∀ j, B j ≃o T j)

theorem union_reading
    (fi : ∀ j, Function.Injective (i j)) (fr : ∀ j, Function.Injective (r j))
    (older : ∀ j l, j ≤ l → ∀ x, ∃ y, i l y = i j x ∧ r l (u l y) = r j (u j x))
    (di : ∀ a, a ≠ ⊥ → ∃ j x, i j x ≠ ⊥ ∧ i j x ≤ a)
    (dr : ∀ a, a ≠ ⊥ → ∃ j x, r j x ≠ ⊥ ∧ r j x ≤ a) :
    ∃! e : A ≃o M, ∀ j x, e (i j x) = r j (u j x) := by
  let l := fun j => (r j).comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (u j))
  obtain ⟨e,h⟩ := union_iso i l fi (fun j => (fr j).comp (u j).injective) older di (by
    intro x hx
    obtain ⟨j,t,n,k⟩ := dr _ hx
    obtain ⟨z,rfl⟩ := (u j).surjective t
    exact ⟨j,z,n,k⟩)
  refine ⟨e,h,fun f hf => ?_⟩
  have eq := union_ext i di (CompleteLatticeHom.OrderIso.toCompleteLatticeHom f)
    (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e) (fun j x => (hf j x).trans (h j x).symm)
  exact OrderIso.ext <| funext fun x => DFunLike.congr_fun eq x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
