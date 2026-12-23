import Formalizations.UniversalNull.FreeInputs

/-! Canonical identification of two independent products. Moving the
first factor alone fixes exactly the second one if the first action
has full orbit saturation on nonzero conditions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {Y T A M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra M]
    {l : CompleteLatticeHom Y A} {r : CompleteLatticeHom T A}

variable (h : FreeColumns l r)

include h in
theorem FreeColumns.identify {u : CompleteLatticeHom Y M} {v : CompleteLatticeHom T M}
    (k : FreeColumns u v) :
    ∃! e : A ≃o M, (∀ y, e (l y) = u y) ∧ (∀ t, e (r t) = v t) := by
  let δ : Dynamics M := ⟨fun _ => OrderIso.refl _,fun _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨w,inj,a,b,ran⟩ := fixed_from_basis u v δ l r h.dense
    (fun _ _ => rfl) (fun _ _ => rfl) (fun y t => (k.zero y t).trans (h.zero y t).symm)
    (fun p np _ => k.dense p np)
  have all : range w = range (CompleteLatticeHom.id M) := by
    ext x
    exact iff_of_true ((ran x).mpr fun _ => rfl) ⟨x,rfl⟩
  obtain ⟨e,eq,_⟩ := same_image w (CompleteLatticeHom.id M) inj Function.injective_id all
  refine ⟨e,⟨fun y => (eq _).trans (a y),fun t => (eq _).trans (b t)⟩,?_⟩
  rintro f ⟨fl,fr⟩
  have q := h.ext (CompleteLatticeHom.OrderIso.toCompleteLatticeHom f) w
    (fun y => (fl y).trans (a y).symm) (fun t => (fr t).trans (b t).symm)
  exact OrderIso.ext (funext fun x => (DFunLike.congr_fun q x).trans (eq x).symm)

include h in
theorem FreeColumns.moveLeft (a : Y ≃o Y) :
    FreeColumns (l.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom a)) r := by
  refine ⟨h.injL.comp a.injective,h.injR,?_,?_⟩
  · intro x t nx nt
    apply h.independent _ _ _ nt
    exact fun e => nx (a.injective (e.trans (BotHomClass.map_bot a).symm))
  intro x ne
  obtain ⟨y,t,n,b⟩ := h.dense x ne
  obtain ⟨z,rfl⟩ := a.surjective y
  exact ⟨z,t,n,b⟩

include h in
theorem FreeColumns.action (α : Dynamics Y) :
    ∃ β : Dynamics A, (∀ g y, β.map g (l y) = l (α.map g y)) ∧
      ∀ g t, β.map g (r t) = r t := by
  choose f law using fun g => (h.identify (h.moveLeft (α.map g))).exists
  have a (g y) : f g (l y) = l (α.map g y) := (law g).1 y
  have b (g t) : f g (r t) = r t := (law g).2 t
  refine ⟨⟨f,?_,?_⟩,a,b⟩
  · intro x
    have eq := h.ext (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (f 1))
      (CompleteLatticeHom.id A) (fun y => (a 1 y).trans (congrArg l (α.one y))) (b 1)
    exact DFunLike.congr_fun eq x
  intro g k x
  have eq := h.ext (CompleteLatticeHom.OrderIso.toCompleteLatticeHom ((f k).trans (f g)))
    (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (f (g*k))) (by
      intro y
      change f g (f k (l y)) = f (g*k) (l y)
      rw [a,a,a,α.mul]) (by
      intro t
      change f g (f k (r t)) = f (g*k) (r t)
      rw [b,b,b])
  exact DFunLike.congr_fun eq x

variable (α : Dynamics Y) (β : Dynamics A)
    (comm : ∀ g y, β.map g (l y) = l (α.map g y))
    (fix : ∀ g t, β.map g (r t) = r t)

include h comm fix in
theorem FreeColumns.fixed_right (top : ∀ y, y ≠ ⊥ → (⨆ g, α.map g y) = ⊤) (x : A) :
    x ∈ range r ↔ ∀ g, β.map g x = x := by
  constructor
  · rintro ⟨t,rfl⟩ g
    exact fix g t
  intro stable
  let t := ⨆ w, ⨆ (_ : r w ≤ x), w
  have small : r t ≤ x := by
    unfold t
    rw [_root_.map_iSup₂]
    exact iSup₂_le fun _ l => l
  refine ⟨t,le_antisymm small ?_⟩
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra no
  obtain ⟨y,w,n,le⟩ := h.dense _ no
  have ny := (not_or.mp (mt (h.zero y w).mpr n)).1
  have b : r w ≤ x := by
    have sat : (⨆ g, l (α.map g y)) = ⊤ := by
      rw [← _root_.map_iSup,top _ ny,TopHomClass.map_top]
    rw [← top_inf_eq (r w),← sat,iSup_inf_eq]
    apply iSup_le
    intro g
    rw [← comm,← fix g w,← InfHomClass.map_inf]
    exact ((β.map g).monotone (le.trans inf_le_left)).trans_eq (stable g)
  have z : r w ≤ r t := OrderHomClass.mono r (le_iSup₂_of_le w b le_rfl)
  exact n (bot_unique ((le_inf (inf_le_right.trans z) (le.trans inf_le_right)).trans
    inf_compl_eq_bot.le))

open Birth
open scoped InfinitaryCombinatorics.Forcing

theorem open_saturation {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (τ : Dynamics (ForestBA Z)) (act : ∀ g p, τ.map g (cone p) = cone (moveOpen g p))
    (x : ForestBA Z) (nx : x ≠ ⊥) : (⨆ g, τ.map g x) = ⊤ := by
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ nx
  apply top_unique
  apply (cone_span _).2
  rintro _ ⟨_,q,rfl⟩
  apply cone_le_iSup_iff.mpr
  intro s _
  let u : OpenPart Z := ⟨p.val,p.property.1⟩
  obtain ⟨y,hy,gy⟩ := (dense_of_mem_residual (orbit_open u p.property.2)).inter_open_nonempty
    _ s.property.1 s.property.2
  obtain ⟨g,hg⟩ := mem_iUnion.mp gy
  let t : OpenPos Z := ⟨s.val ∩ (Birth.pull g u).val,s.property.1.inter (Birth.pull g u).property,
    ⟨y,hy,hg⟩⟩
  have sub : t ≤ moveOpen g⁻¹ p := by
    change t.val ⊆ (fun w => (g⁻¹)⁻¹ • w) ⁻¹' p.val
    rw [inv_inv]
    exact inter_subset_right
  refine ⟨t,inter_subset_left,g⁻¹,(cone_mono sub).trans ?_⟩
  rw [← act]
  exact (τ.map _).monotone hp

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
