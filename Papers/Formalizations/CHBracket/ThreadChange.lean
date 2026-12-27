import Formalizations.CHBracket.NamedIteration

/-!
# Changing the algebras in a countable support limit

Commutation with the embeddings gives commutation with their left
adjoints. An isomorphism of the towers below the cut acts on the
allowed threads in both directions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace CS
variable {D : Λ → Type} {s t u : WithTop Λ} {M N : System.{0} (WithTop Λ)}

variable {e : ∀ i : Iio t, M.BA i.val ≃o N.BA i.val}

namespace Respects

theorem reverse (h : Respects e) : Respects (M := N) (N := M) (fun i => (e i).symm) := by
  intro i j l b
  apply (e j).injective
  rw [OrderIso.apply_symm_apply,h i j l,OrderIso.apply_symm_apply]

theorem left (h : Respects e) (i j : Iio t) (l : i ≤ j) (b : M.BA j.val) :
    project (N.incl (show i.val ≤ j.val from l)) (e j b) =
      e i (project (M.incl (show i.val ≤ j.val from l)) b) := by
  refine le_antisymm ((project_le _).mpr ?_) ?_
  · rw [← h i j l]
    exact (e j).monotone (le_map_project _ _)
  rw [← OrderIso.le_symm_apply,project_le,← (e j).le_iff_le,h i j l,
    OrderIso.apply_symm_apply]
  exact le_map_project _ _

def change (h : Respects e) (v : Threads M t) : Threads N t := by
  refine ⟨fun i => e i (v.val i),⟨fun i k => ?_,fun i j l => ?_⟩,?_⟩
  · exact v.property.1.1 i ((e i).injective (k.trans (map_bot _).symm))
  · rw [h.left i j l,v.property.1.2 i j l]
  rcases v.property.2 with a|⟨i,a⟩
  · exact .inl a
  exact .inr ⟨i,fun j l => (congrArg (e j) (a j l)).trans (h i j l _)⟩

def threadsIso (h : Respects e) : Threads M t ≃o Threads N t where
  toFun := h.change
  invFun := h.reverse.change
  left_inv _ := Subtype.ext (funext fun _ => OrderIso.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (funext fun _ => OrderIso.apply_symm_apply _ _)
  map_rel_iff' := ⟨fun a i => (e i).le_iff_le.mp (a i),
    fun a i => (e i).le_iff_le.mpr (a i)⟩

end Respects

variable {H K : Type} [Preorder H] [Preorder K]

theorem order_link (f : H ≃o K) : DenseLink f where
  mono := f.monotone
  dense k := ⟨_,(f.apply_symm_apply k).le⟩
  reflects l := cone_mono (f.le_iff_le.mp l)

def onCompletion (f : H ≃o K) : Completion H ≃o Completion K :=
  (order_link f).iso.symm

theorem iso_cone (f : H ≃o K) (p : H) :
    onCompletion f (cone p) = cone (f p) :=
  (order_link f).iso.symm_apply_eq.mpr ((order_link f).iso_cone p).symm

end CS

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
