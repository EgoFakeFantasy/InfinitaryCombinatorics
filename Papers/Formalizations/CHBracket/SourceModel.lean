import Formalizations.CHBracket.Realization

/-!
# The source κ-model

All of the well-orders and short sequences in this argument are actual
graphs of ordered pairs in the transitive set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Samples
variable (S : Samples m)

def source : Realization m where
  T := S.src
  size := S.smallSrc
  inh := ⟨⟨_,S.base⟩⟩
  val a := a.val.val
  closed a z h := by
    let y := node a.val ⟨z,h⟩
    exact ⟨⟨y,S.down _ a.property _ h⟩,rfl⟩
  run a _ := a.val
  mem a b := ⟨fun h => Eventually.of_forall fun _ => h,fun h => h.exists.choose_spec⟩
  sep a b := ⟨⟨_,S.srcClosed.sep _ a.property _ b.property⟩,rfl⟩
  skolem φ b f := ⟨⟨_,S.srcClosed.all φ (fun i => (b i).val) (fun i => (f i).val)
    (fun i => (b i).property) (fun i => (f i).property)⟩,rfl⟩

theorem src_mem {z : Z} : z ∈ S.source.U ↔ ∃ a : S.src, a.val.val = z :=
  S.source.elems

theorem src_hit {a : Node κ} (h : a ∈ S.src) : a.val ∈ S.source.U :=
  S.src_mem.mpr ⟨⟨a,h⟩,rfl⟩

theorem hasK : K κ ∈ S.source.U := S.src_hit S.base

theorem source_size : S.source.U.card = κ := by
  apply le_antisymm
  · apply fits_iff.mp
    exact (mk_le_of_surjective S.source.onto).trans S.smallSrc
  have h := ZFSet.card_mono (S.source.transitive.subset_of_mem S.hasK)
  rwa [K,Ordinal.card_toZFSet,card_ord] at h

theorem wellorders : S.source.world.hasWellOrders := by
  intro x hx
  obtain ⟨a,rfl⟩ := S.src_mem.mp hx
  exact ⟨orderType a.val,S.src_hit (S.size _ a.property),enumerate a.val,
    S.src_hit (S.chart _ a.property)⟩

theorem sequences (i : Stage κ) (f : Iio i → Z) (h : ∀ j, f j ∈ S.source.U) :
    seq i f ∈ S.source.U := by
  choose a ha using fun j => S.src_mem.mp (h j)
  have g := S.src_hit (S.short i (fun j => (a j).val) (fun j => (a j).property))
  change seq i (fun j => (a j).val.val) ∈ S.source.U at g
  rwa [funext ha] at g

def initial : KModel κ :=
  ⟨S.source.world,S.wellorders,S.source_size,S.hasK,S.sequences⟩

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
