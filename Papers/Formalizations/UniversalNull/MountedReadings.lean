import Formalizations.UniversalNull.SampleInjections

/-! Initial fixed readings. On each of the two columns they have an
explicit formula. These formulas force uniqueness and naturality for
every injection of pins and every injection of additional positions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

theorem swap_free {Y T A : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra A]
    {l : CompleteLatticeHom Y A} {r : CompleteLatticeHom T A} (h : FreeColumns l r) : FreeColumns r l := by
  refine ⟨h.injR,h.injL,fun t y nt ny => ?_,?_⟩
  · rw [inf_comm]
    exact h.independent y t ny nt
  intro x nx
  obtain ⟨y,t,n,a⟩ := h.dense x nx
  exact ⟨t,y,by rw [inf_comm];exact ⟨n,a⟩⟩


variable [Nonempty Z] [CompactSpace Z] {F G : Type} [Fintype I] [Fintype J]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {i : CompleteLatticeHom (RowBA Z I) (Extension (inputs b a I) (ForestBA Z))}
    {j : CompleteLatticeHom (RowBA Z J) (Extension (inputs b a J) (ForestBA Z))}
    {U : CompleteLatticeHom (RowBA Z (F ⊕ I)) (Extension (inputs b a I) (MountBA Z F))}
    {V : CompleteLatticeHom (RowBA Z (G ⊕ J)) (Extension (inputs b a J) (MountBA Z G))}

structure ReadsOn (α : Dynamics (ForestBA Z))
    (i : CompleteLatticeHom (RowBA Z I) (Extension (inputs b a I) (ForestBA Z)))
    (U : CompleteLatticeHom (RowBA Z (F ⊕ I)) (Extension (inputs b a I) (MountBA Z F))) :
    Prop where
  inj : Function.Injective U
  pin : ∀ x, U (rowsMap (inLeft F I) x) = extend _ _ (labelCol Z F x)
  extra : ∀ y, U (rowsMap (inRight F I) y) = rebase _ (groundCol Z F) (i y)
  fixed : ∀ v, v ∈ range U ↔
    ∀ g, ((mountAct α F).append (tupleMotion b a hb ha I)).map g v = v

theorem initial_reading (s : Sampling b a hb ha e α i) (comp : Compresses (law b a) α)
    (F : Type) : ∃! U, ReadsOn b a hb ha (F := F) α i U := by
  obtain ⟨w,inj,ex,pin,fix⟩ := (mounted_free Z F).fixed_inputs α (mountAct α F)
    (mount_ground_eq α) (mount_label_eq α) b a hb ha comp (swap_free (sum_free Z F I))
    i s.inj s.fixed
  exact ⟨w,⟨inj,pin,ex,fix⟩,fun v hv => (sum_free Z F I).ext v w
    (fun x => (hv.pin x).trans (pin x).symm) (fun y => (hv.extra y).trans (ex y).symm)⟩

omit [CompactSpace Z] [Fintype I] [Fintype J] in
theorem rows_left (f : F ↪ G) (d : I ↪ J) (x : RowBA Z F) :
    rowsMap (f.sumMap d) (rowsMap (inLeft F I) x) =
      rowsMap (inLeft G J) (rowsMap f x) := by
  have e : (inLeft F I).trans (f.sumMap d) = f.trans (inLeft G J) := by
    apply Function.Embedding.ext; intro; rfl
  exact (DFunLike.congr_fun (rows_comp _ _) x).symm.trans
    ((congrArg (fun h => rowsMap h x) e).trans (DFunLike.congr_fun (rows_comp _ _) x))

omit [CompactSpace Z] [Fintype I] [Fintype J] in
theorem rows_right (f : F ↪ G) (d : I ↪ J) (x : RowBA Z I) :
    rowsMap (f.sumMap d) (rowsMap (inRight F I) x) =
      rowsMap (inRight G J) (rowsMap d x) := by
  have e : (inRight F I).trans (f.sumMap d) = d.trans (inRight G J) := by
    apply Function.Embedding.ext; intro; rfl
  exact (DFunLike.congr_fun (rows_comp _ _) x).symm.trans
    ((congrArg (fun h => rowsMap h x) e).trans (DFunLike.congr_fun (rows_comp _ _) x))

theorem reading_natural (s : Sampling b a hb ha e α i) (t : Sampling b a hb ha e α j)
    (u : ReadsOn b a hb ha α i U) (v : ReadsOn b a hb ha α j V)
    (f : F ↪ G) (d : I ↪ J) (x : RowBA Z (F ⊕ I)) :
    V (rowsMap (f.sumMap d) x) =
      rebase _ (mountMap f) (pickInputs b a d _ (U x)) := by
  have eq := (sum_free Z F I).ext (V.comp (rowsMap (f.sumMap d)))
    ((rebase _ (mountMap f)).comp ((pickInputs b a d _).comp U))
    (by
      intro y
      simp only [CompleteLatticeHom.comp_apply,rows_left,u.pin,v.pin,pick_base,rebase_comm,
        mount_label])
    (by
      intro z
      simp only [CompleteLatticeHom.comp_apply,rows_right,u.extra,v.extra,pick_lift,
        sample_pick b a hb ha s t,rebase_comp]
      have e : (mountMap (Z := Z) f).comp (groundCol Z F) = groundCol Z G :=
        CompleteLatticeHom.ext (mount_ground f)
      rw [e])
  exact DFunLike.congr_fun eq x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
