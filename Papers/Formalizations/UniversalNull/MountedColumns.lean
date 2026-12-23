import Formalizations.UniversalNull.RowInjections

/-! At birth all the A_F are actual product completions. The actions
and embeddings along injections form one equivariant diagram. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

abbrev MountBA (Z : Type u) [TopologicalSpace Z] (I : Type) := Completion (Mounted Z I)

variable [Nonempty Z]

scoped instance hasRows : Nonempty (Rows Z I) := ⟨rowUnit Z I⟩
scoped instance hasOpenPos : Nonempty (OpenPos Z) :=
  ⟨⟨univ,isOpen_univ,⟨⟨fun _ => Classical.arbitrary Z⟩,mem_univ _⟩⟩⟩

def groundCol (Z : Type u) [TopologicalSpace Z] [Nonempty Z] (I : Type) :
    CompleteLatticeHom (ForestBA Z) (MountBA Z I) :=
  (Product.fst (OpenPos Z) (Rows Z I)).embed

def labelCol (Z : Type u) [TopologicalSpace Z] [Nonempty Z] (I : Type) :
    CompleteLatticeHom (RowBA Z I) (MountBA Z I) :=
  (Product.snd (OpenPos Z) (Rows Z I)).embed

theorem mounted_free (Z : Type u) [TopologicalSpace Z] [Nonempty Z] (I : Type) :
    FreeColumns (groundCol Z I) (labelCol Z I) := product_free _ _

theorem mount_cone (p : Mounted Z I) :
    groundCol Z I (cone p.1) ⊓ labelCol Z I (cone p.2) = cone p :=
  Product.rectangle _ _

def restrictMount (f : I ↪ J) (p : Mounted Z J) : Mounted Z I :=
  (p.1,restrictRow f p.2)

theorem mount_projection (f : I ↪ J) : IsProjection (restrictMount (Z := Z) f) where
  mono _ _ h := ⟨h.1,(row_projection f).mono h.2⟩
  dense p := by
    obtain ⟨q,l⟩ := (row_projection f).dense p.2
    exact ⟨(p.1,q),le_rfl,l⟩
  lift q p h := by
    obtain ⟨u,l,t⟩ := (row_projection f).lift q.2 p.2 h.2
    exact ⟨(p.1,u),⟨h.1,l⟩,le_rfl,t⟩

def mountMap (f : I ↪ J) : CompleteLatticeHom (MountBA Z I) (MountBA Z J) :=
  (mount_projection f).embed

theorem mount_inj (f : I ↪ J) : Function.Injective (mountMap (Z := Z) f) :=
  (mount_projection f).injective

theorem mount_id (p : MountBA Z I) : mountMap (Function.Embedding.refl I) p = p :=
  completion_ext fun _ => (mount_projection (Function.Embedding.refl I)).cone_embed

theorem mount_comp (f : I ↪ J) (g : J ↪ K) :
    mountMap (Z := Z) (f.trans g) = (mountMap g).comp (mountMap f) :=
  (mount_projection f).embed_comp (mount_projection g)

theorem mount_ground (f : I ↪ J) (y : ForestBA Z) :
    mountMap f (groundCol Z I y) = groundCol Z J y := by
  apply completion_ext
  intro q
  exact (mount_projection f).cone_embed.trans
    ((Product.fst (OpenPos Z) (Rows Z I)).cone_embed.trans
      (Product.fst (OpenPos Z) (Rows Z J)).cone_embed.symm)

theorem mount_label (f : I ↪ J) (x : RowBA Z I) :
    mountMap f (labelCol Z I x) = labelCol Z J (rowsMap f x) := by
  apply completion_ext
  intro q
  exact (mount_projection f).cone_embed.trans
    ((Product.snd (OpenPos Z) (Rows Z I)).cone_embed.trans
      ((row_projection f).cone_embed.symm.trans
        (Product.snd (OpenPos Z) (Rows Z J)).cone_embed.symm))

variable (α : Dynamics (ForestBA Z))

def mountAct (I : Type) := ((mounted_free Z I).action α).choose

theorem mount_ground_eq (g : Move) (y : ForestBA Z) :
    (mountAct α I).map g (groundCol Z I y) = groundCol Z I (α.map g y) :=
  ((mounted_free Z I).action α).choose_spec.1 g y

theorem mount_label_eq (g : Move) (t : RowBA Z I) :
    (mountAct α I).map g (labelCol Z I t) = labelCol Z I t :=
  ((mounted_free Z I).action α).choose_spec.2 g t

theorem mount_equivariant (f : I ↪ J) (g : Move) (x : MountBA Z I) :
    (mountAct α J).map g (mountMap f x) = mountMap f ((mountAct α I).map g x) := by
  have e := (mounted_free Z I).ext
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom ((mountAct α J).map g)).comp (mountMap f))
    ((mountMap f).comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom ((mountAct α I).map g)))
    (by
      intro y
      change (mountAct α J).map g (mountMap f (groundCol Z I y)) =
        mountMap f ((mountAct α I).map g (groundCol Z I y))
      rw [mount_ground,mount_ground_eq,mount_ground_eq,mount_ground])
    (by
      intro t
      change (mountAct α J).map g (mountMap f (labelCol Z I t)) =
        mountMap f ((mountAct α I).map g (labelCol Z I t))
      rw [mount_label,mount_label_eq,mount_label_eq,mount_label])
  exact DFunLike.congr_fun e x

theorem mount_compress {μ : Measure Input} [IsProbabilityMeasure μ]
    (comp : Compresses μ α) (I : Type) : Compresses μ (mountAct α I) :=
  (mounted_free Z I).compression α (mountAct α I) (mount_ground_eq α) (mount_label_eq α) comp

theorem mount_fixed [CompactSpace Z] (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p))
    (x : MountBA Z I) : x ∈ range (labelCol Z I) ↔ ∀ g, (mountAct α I).map g x = x :=
  (mounted_free Z I).fixed_right α (mountAct α I) (mount_ground_eq α) (mount_label_eq α)
    (open_saturation α act) x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
