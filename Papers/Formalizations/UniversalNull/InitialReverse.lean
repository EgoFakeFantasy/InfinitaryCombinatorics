import Formalizations.UniversalNull.SplitTuple
import Formalizations.UniversalNull.MountedReadings

/-! The reverse sampler at birth. A single extension of the two
Boolean homomorphisms works for every extra tuple, every measurable
mask and every element of the completed row algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp

section
variable {Y T A M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra M]
    {l : CompleteLatticeHom Y A} {r : CompleteLatticeHom T A}

theorem cut_pull (θ : BoundedLatticeHom A M) (u : CompleteLatticeHom Y M)
    (agree : ∀ y, θ (l y) = u y) (a : A) (m : Point Y → ℝ≥0∞) :
    (along θ).run ((cutOp a).run ((along l.toBoundedLatticeHom).run m)) =
      (cutOp (θ a)).run ((along u.toBoundedLatticeHom).run m) := by
  funext x
  have eq : stonePull l.toBoundedLatticeHom (stonePull θ x) =
      stonePull u.toBoundedLatticeHom x := by
    apply BoundedLatticeHom.ext
    intro y
    exact congrArg x (agree y)
  change (traceSet a).indicator (fun z => m (stonePull l.toBoundedLatticeHom z))
    (stonePull θ x) = (traceSet (θ a)).indicator _ x
  by_cases h : x ∈ traceSet (θ a)
  · rw [indicator_of_mem (show stonePull θ x ∈ traceSet a from h),indicator_of_mem h,eq]
    rfl
  rw [indicator_of_notMem (show stonePull θ x ∉ traceSet a from h),indicator_of_notMem h]

theorem FreeColumns.reverse_hit (h : FreeColumns l r) (α : Dynamics Y) (β : Dynamics A)
    (comm : ∀ g y, β.map g (l y) = l (α.map g y))
    (fix : ∀ g t, β.map g (r t) = r t) (sat : ∀ y, y ≠ ⊥ → (⨆ g, α.map g y) = ⊤)
    (u : CompleteLatticeHom Y M) (j : CompleteLatticeHom T M) (inj : Function.Injective j)
    (θ : BoundedLatticeHom A M) (left : ∀ y, θ (l y) = u y) (right : ∀ t, θ (r t) = j t)
    (x : A) (nx : x ≠ ⊥) : ∃ g, θ (β.map g x) ≠ ⊥ := by
  obtain ⟨y,t,n,le⟩ := h.dense _ nx
  obtain ⟨ny,nt⟩ := not_or.mp (mt (h.zero y t).mpr n)
  have full : (⨆ g, u (α.map g y)) = ⊤ := by
    rw [← _root_.map_iSup,sat y ny,TopHomClass.map_top]
  by_contra! no
  apply nt
  apply inj
  rw [BotHomClass.map_bot,← top_inf_eq (j t),← full,iSup_inf_eq]
  apply bot_unique
  refine iSup_le fun g => ?_
  have v := OrderHomClass.mono θ ((β.map g).monotone le)
  rw [InfHomClass.map_inf,comm,fix,InfHomClass.map_inf,left,right,no] at v
  exact v
end

variable [Nonempty Z] [Fintype I] [Fintype J]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {i : CompleteLatticeHom (RowBA Z I) (Extension (inputs b a I) (ForestBA Z))}
    {j : CompleteLatticeHom (RowBA Z J) (Extension (inputs b a J) (ForestBA Z))}
    {k : CompleteLatticeHom (RowBA Z (I ⊕ J)) (Extension (inputs b a (I ⊕ J)) (ForestBA Z))}
    {V : CompleteLatticeHom (RowBA Z (I ⊕ J)) (Extension (inputs b a J) (MountBA Z I))}

structure ReverseAt (i : CompleteLatticeHom (RowBA Z I) (Extension (inputs b a I) (ForestBA Z)))
    (θ : BoundedLatticeHom (MountBA Z I) (Extension (inputs b a I) (ForestBA Z))) : Prop where
  ground : ∀ y, θ (groundCol Z I y) = extend _ _ y
  label : ∀ x, θ (labelCol Z I x) = i x

theorem initial_reverse (i : CompleteLatticeHom (RowBA Z I)
    (Extension (inputs b a I) (ForestBA Z))) : ∃ θ, ReverseAt b a i θ := by
  obtain ⟨θ,l,r⟩ := (mounted_free Z I).sampler (extend _ _).toBoundedLatticeHom
    i.toBoundedLatticeHom
  exact ⟨θ,l,r⟩

variable {θ : BoundedLatticeHom (MountBA Z I) (Extension (inputs b a I) (ForestBA Z))}
    (h : ReverseAt b a i θ) (hi : Sampling b a hb ha e α i)

include h hi in
theorem initial_reverse_hit [CompactSpace Z]
    (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p)) (x : MountBA Z I) (nx : x ≠ ⊥) :
    ∃ g, θ ((mountAct α I).map g x) ≠ ⊥ :=
  (mounted_free Z I).reverse_hit α (mountAct α I) (mount_ground_eq α) (mount_label_eq α)
    (open_saturation α act) (extend _ _) i hi.inj θ h.ground h.label x nx

set_option maxHeartbeats 650000 in
include h hi in
theorem reverse_identity [CompactSpace Z] (hj : Sampling b a hb ha e α j)
    (hk : Sampling b a hb ha e α k) (hv : ReadsOn b a hb ha α j V)
    (D : NameIntegral (booleanState θ)) {H : Set (J → Input)} (mH : MeasurableSet H)
    (x : RowBA Z (I ⊕ J)) :
    D.massOp.run (massAt (inputs b a J) H (V x)) =
      massAt (inputs b a J) H (splitTuple _ b a I J (k x)) := by
  refine row_identity D V.toBoundedLatticeHom ((splitTuple _ b a I J).comp k) H mH ?_ x
  intro p q
  change D.massOp.run (massAt _ H (V (cone (sumRow p q)))) =
    massAt _ H (splitTuple _ b a I J (k (cone (sumRow p q))))
  rw [eval_mass,← sum_cone,inf_comm,InfHomClass.map_inf,hv.extra,hv.pin,
    InfHomClass.map_inf,← sample_pick b a hb ha hi hk,
    ← sample_pick b a hb ha hj hk,InfHomClass.map_inf,split_prefix,split_extra,
    mass_cut,mass_cut,mass_lift _ mH,mass_lift _ mH,cut_pull _ _ h.ground,h.label]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
