import Formalizations.UniversalNull.RandomCompression
import Formalizations.UniversalNull.CompressionTransfer
import Formalizations.UniversalNull.TransportedReverse

/-! Old rectangles for both kinds of diagram. At a directed union the
fixed mask is top. In a product the index is a singleton and the mask
comes from the fixed factor. No density is imposed on random extensions. -/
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

structure Stages {κ : Type v} [Preorder κ] (B : κ → Type u)
    [∀ i, CompleteBooleanAlgebra (B i)] (A : Type u) [CompleteBooleanAlgebra A] where
  act : Dynamics A
  early : ∀ j, Dynamics (B j)
  emb : ∀ j, CompleteLatticeHom (B j) A
  inj : ∀ j, Function.Injective (emb j)
  commute : ∀ j g p, act.map g (emb j p) = emb j ((early j).map g p)
  nested : ∀ i j, i ≤ j → ∃ f : CompleteLatticeHom (B i) (B j), (emb j).comp f = emb i
  masks : Set A
  stable : ∀ w ∈ masks, ∀ g, act.map g w = w
  meet : ∀ w ∈ masks, ∀ t ∈ masks, w ⊓ t ∈ masks

def Invariant (α : Dynamics A) (H : Subgroup Move) (p : A) :=
  ∀ g ∈ H, α.map g p = p

def localGroup (L : Set Input) : Subgroup Move where
  carrier := {g | Inside L g}
  one_mem' := by show Inside L 1; simp [Inside]
  mul_mem' := by
    intro g h a b y hy
    rw [mul_smul,b y hy,a y hy]
  inv_mem' := fun {g} h => Inside.inv h

theorem Inside.commute {L K : Set Input} {g h : Move} (l : Inside L g) (k : Inside K h)
    (dis : Disjoint L K) : g*h = h*g := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change (g*h) • y = (h*g) • y
  rw [mul_smul,mul_smul]
  by_cases a : y ∈ K
  · rw [l y (fun e => disjoint_left.mp dis e a),
      l _ (fun e => disjoint_left.mp dis e ((k.mem _).mpr a))]
  by_cases b : y ∈ L
  · rw [k y a,k _ (disjoint_left.mp dis ((l.mem _).mpr b))]
  rw [k y a,l y b,k y a]

variable (F : Stages B A)

def Stages.Old (p : A) := ∃ j a w, w ∈ F.masks ∧ p = F.emb j a ⊓ w

def Stages.DenseAt (H : Subgroup Move) (b : A) :=
  ∀ p, p ≠ ⊥ → p ≤ b → Invariant F.act H p → ∃ q, F.Old q ∧ q ≠ ⊥ ∧ q ≤ p

variable {F}

theorem Stages.Old.inf {x y : A} (hx : F.Old x) (hy : F.Old y) : F.Old (x ⊓ y) := by
  obtain ⟨i,a,w,hw,rfl⟩ := hx
  obtain ⟨j,b,t,ht,rfl⟩ := hy
  obtain ⟨k,l,r⟩ := exists_ge_ge i j
  obtain ⟨u,hu⟩ := F.nested _ _ l
  obtain ⟨v,hv⟩ := F.nested _ _ r
  refine ⟨k,u a ⊓ v b,w ⊓ t,F.meet w hw t ht,?_⟩
  rw [InfHomClass.map_inf,← hu,← hv]
  exact inf_inf_inf_comm _ _ _ _

omit [IsDirectedOrder κ] in
theorem Stages.Old.move {x : A} (hx : F.Old x) (g : Move) : F.Old (F.act.map g x) := by
  obtain ⟨j,a,w,h,rfl⟩ := hx
  exact ⟨j,(F.early j).map g a,w,h,by rw [InfHomClass.map_inf,F.commute,F.stable w h]⟩

omit [IsDirectedOrder κ] in
theorem Stages.DenseAt.fixed {H : Subgroup Move} {b : A} (d : F.DenseAt H b)
    {p : A} (ne : p ≠ ⊥) (le : p ≤ b) (inv : Invariant F.act H p) :
    ∃ j a w, w ∈ F.masks ∧ Invariant (F.early j) H a ∧
      F.emb j a ⊓ w ≠ ⊥ ∧ F.emb j a ⊓ w ≤ p := by
  obtain ⟨_,⟨j,a,w,h,rfl⟩,n,k⟩ := d p ne le inv
  let s := fun g : H => (F.early j).map g.val a
  refine ⟨j,⨆ g, s g,w,h,?_,?_,?_⟩
  · intro g hg
    let t : H := ⟨g,hg⟩
    rw [_root_.map_iSup]
    simp only [s,(F.early j).mul]
    exact (Equiv.mulLeft t).surjective.iSup_comp s
  · intro z
    apply n
    have e : a ≤ ⨆ g, s g :=
      ((F.early j).one a).ge.trans (le_iSup s (1 : H))
    exact bot_unique ((inf_le_inf (OrderHomClass.mono (F.emb j) e) le_rfl).trans_eq z)
  rw [_root_.map_iSup,iSup_inf_eq]
  apply iSup_le
  intro g
  change F.emb j ((F.early j).map g.val a) ⊓ w ≤ p
  have e := (F.act.map g.val).monotone k
  rwa [InfHomClass.map_inf,F.commute,F.stable w h,inv _ g.property] at e

variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {γ : Measure Ω} [IsProbabilityMeasure γ] (F) (s : Motion Move Ω γ)

def Stages.append : Stages (fun i => Extension γ (B i)) (Extension γ A) where
  act := F.act.append s
  early j := (F.early j).append s
  emb j := rebase γ (F.emb j)
  inj j := rebase_inj γ (F.emb j) (F.inj j)
  commute j g p := s.natural _ _ _ (F.commute j) g (present γ _ p)
  nested i j le := by
    obtain ⟨u,e⟩ := F.nested i j le
    refine ⟨rebase γ u,?_⟩
    apply CompleteLatticeHom.ext
    intro v
    exact (rebase_comp γ u (F.emb j) v).trans (by rw [e])
  masks := extend γ A '' F.masks
  stable := by
    rintro _ ⟨w,h,rfl⟩ g
    change extend γ A (F.act.map g w) = _
    rw [F.stable w h]
  meet := by
    rintro _ ⟨w,h,rfl⟩ _ ⟨t,k,rfl⟩
    exact ⟨_,F.meet w h t k,InfHomClass.map_inf _ _ _⟩

omit [IsDirectedOrder κ] in
theorem Stages.Old.append {x : A} (hx : F.Old x) : (F.append s).Old (extend γ A x) := by
  obtain ⟨j,a,w,h,rfl⟩ := hx
  refine ⟨j,extend γ _ a,extend γ A w,⟨w,h,rfl⟩,?_⟩
  rw [InfHomClass.map_inf]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
