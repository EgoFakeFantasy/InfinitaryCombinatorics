import Formalizations.UniversalNull.FreeColumns
import Formalizations.UniversalNull.InitialSampling

/-! Fixed algebras after adjoining an independent stationary forcing
and then recomputing a random tuple. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {Y T A M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra M]
    {l : CompleteLatticeHom Y A} {r : CompleteLatticeHom T A}

variable (h : FreeColumns l r) (α : Dynamics Y) (β : Dynamics A)
    (comm : ∀ g y, β.map g (l y) = l (α.map g y))
    (fix : ∀ g t, β.map g (r t) = r t)

include h comm fix in
theorem FreeColumns.compression {μ : Measure Input} [IsProbabilityMeasure μ]
    (comp : Compresses μ α) : Compresses μ β := by
  intro L reg v nv ε pos
  obtain ⟨x,t,n,le⟩ := h.dense _ nv
  have z := not_or.mp (mt (h.zero x t).mpr n)
  obtain ⟨m,c,d,s,b,k⟩ := comp L reg x z.1 ε pos
  refine ⟨m,c,d,s,b,?_⟩
  intro no
  have eq := bot_unique ((return_mono μ β le (Subset.rfl (s := L)) c).trans no.le)
  rw [return_mask μ β _ _ _ _ (fun g _ => fix g t),
    ← return_lift μ α β l (fun g a => (comm g a).symm)] at eq
  exact k (((h.independent_input (returnEvent μ α x L c) t).mp eq).resolve_right z.2)

def FreeColumns.system : Stages (fun _ : Unit => Y) A where
  act := β
  early _ := α
  emb _ := l
  inj _ := h.injL
  commute _ := comm
  nested _ _ _ := ⟨CompleteLatticeHom.id _,by apply CompleteLatticeHom.ext; intro; rfl⟩
  masks := range r
  stable := by rintro _ ⟨w,rfl⟩ g; exact fix g w
  meet := by rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩; exact ⟨_,InfHomClass.map_inf _ u v⟩

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {S : Type u} [CompleteBooleanAlgebra S] {ι : Type} [Fintype ι]

include h comm fix in
theorem FreeColumns.fixed_inputs (comp : Compresses (law b a) α)
    {i : CompleteLatticeHom S M} {j : CompleteLatticeHom T M}
    (d : FreeColumns i j)
    (u : CompleteLatticeHom S (Extension (inputs b a ι) Y)) (inj : Function.Injective u)
    (fixed : ∀ p, p ∈ range u ↔ ∀ g, (α.append (tupleMotion b a hb ha ι)).map g p = p) :
    ∃ U : CompleteLatticeHom M (Extension (inputs b a ι) A),
      Function.Injective U ∧
      (∀ z, U (i z) = rebase _ l (u z)) ∧ (∀ t, U (j t) = extend _ _ (r t)) ∧
      ∀ p, p ∈ range U ↔ ∀ g, (β.append (tupleMotion b a hb ha ι)).map g p = p := by
  let μ := inputs b a ι
  let s := tupleMotion b a hb ha ι
  apply fixed_from_basis ((rebase μ l).comp u) ((extend μ A).comp r) (β.append s)
    i j d.dense
  · intro g z
    change (β.append s).map g (rebase μ l (u z)) = rebase μ l (u z)
    rw [append_natural α s β l comm]
    exact congrArg (rebase μ l) ((fixed _).mp ⟨z,rfl⟩ g)
  · intro g t
    change extend μ _ (β.map g (r t)) = extend μ _ (r t)
    rw [fix]
  · intro z t
    change rebase μ l (u z) ⊓ extend μ _ (r t) = ⊥ ↔ _
    rw [h.independent_input,d.zero,← BotHomClass.map_bot u,inj.eq_iff]
  intro p np hp
  let F := h.system α β comm fix
  have dense (v) (ne : v ≠ ⊥) : ∃ z, F.Old z ∧ z ≠ ⊥ ∧ z ≤ v := by
    obtain ⟨x,w,n,l⟩ := h.dense v ne
    exact ⟨_,⟨(),x,_,⟨w,rfl⟩,rfl⟩,n,l⟩
  have ca := h.compression α β comm fix comp
  obtain ⟨_,z,_,⟨w,rfl⟩,hz,n,zl⟩ := finite_fixed_rectangles b a hb ha F ca dense p np hp
  obtain ⟨t,rfl⟩ := (fixed _).mpr hz
  exact ⟨t,w,n,zl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
