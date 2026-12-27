import Formalizations.CHBracket.SameOrdinals

/-!
# Two Boolean evaluations over one countable ground

The two algebras may be unrelated. The filter of countable sets lets us
choose the same elementary ground family while imposing both collections
of density and witness requirements.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

open Cardinal InfinitaryCombinatorics.Forcing.Boolean

def labels (A : Type) : A ↪ 𝕍 := by
  let p : A ↪ (#A).ord.ToType := Classical.choice (show Nonempty (A ↪ (#A).ord.ToType) from
    (mk_ord_toType #A).ge)
  exact ⟨fun a => (p a).toOrd.val.toZFSet,
    fun _ _ h => p.injective (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (Ordinal.toZFSet_injective h)))⟩

variable {A B : Type}

def labelSet (s : Set A) : 𝕍 := ZFSet.range fun a : s => labels A a

theorem label_mem (s : Set A) (a : A) : labels A a ∈ labelSet s ↔ a ∈ s := by
  rw [labelSet,ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => (labels A).injective h ▸ i.property,fun m => ⟨⟨a,m⟩,rfl⟩⟩

def labelSets (A : Type) : Set A ↪ 𝕍 where
  toFun := labelSet
  inj' s t h := Set.ext fun a => by rw [← label_mem,← label_mem,h]

variable [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
variable {W : Type 1} (i : 𝕍 ↪ W) (e : Name A ↪ W)

def Chosen (i : 𝕍 ↪ W) (e : Name A ↪ W) (s : Set W) (a : A) : Prop :=
  ∀ G : Ground, G.X = i ⁻¹' s → ∃ E : Evaluation G A, E.S = e ⁻¹' s ∧
    E.C = labels A ⁻¹' G.X ∧ E.U.holds a ∧ Generic E.C (labelSets A ⁻¹' G.X) E.U

theorem choose (a : A) (nz : a ≠ ⊥) : ∀ᶠ s in clubs W, Chosen i e s a := by
  let j := (labels A).trans i
  let d := (labelSets A).trans i
  have k := clubs.each i fun x => clubs.has (e (checked A x))
  have r := clubs.each e fun y => (clubs.has (i (shape y))).and (clubs.has (i (height y)))
  filter_upwards [clubs.small,stable (names A) e,follows e j d,generic j d a nz,k,r]
    with s c h f u v t G eq
  obtain ⟨U,m,g⟩ := u
  let E : Evaluation G A := {
    S := e ⁻¹' s
    C := j ⁻¹' s
    U := U
    small := c.preimage e.injective
    stable := h
    edge := f U g
    check := fun x hx => v x (show x ∈ i ⁻¹' s from eq ▸ hx)
    shape := fun y hy => eq.symm ▸ (show shape y ∈ i ⁻¹' s from (t y hy).1)
    bound := fun y hy => eq.symm ▸ (show height y ∈ i ⁻¹' s from (t y hy).2) }
  exact ⟨E,rfl,by rw [eq];rfl,m,by rw [eq];exact g⟩

theorem two_evaluations {a : A} {b : B} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    ∃ (G : Ground) (E : Evaluation G A) (F : Evaluation G B), E.U.holds a ∧ F.U.holds b ∧
      Over G.result E.result ∧ Over G.result F.result := by
  let X := 𝕍 ⊕ Name A ⊕ Name B
  let i : 𝕍 ↪ X := .inl
  let e : Name A ↪ X := Function.Embedding.inl.trans .inr
  let f : Name B ↪ X := Function.Embedding.inr.trans .inr
  obtain ⟨s,⟨G,t⟩,h,k⟩ := ((grounds i).and ((choose i e a ha).and (choose i f b hb))).exists
  obtain ⟨E,_,_,p,_⟩ := h G t
  obtain ⟨F,_,_,q,_⟩ := k G t
  exact ⟨G,E,F,p,q,E.over,F.over⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
